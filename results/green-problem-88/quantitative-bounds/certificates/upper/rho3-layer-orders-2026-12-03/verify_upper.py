"""Check the conditional-moment certificate on all consistent triples of six-bin paths."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import ceil, floor
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BASE = ROOT / "rho3-path-correlation-2026-12-03"
spec = spec_from_file_location("six_bin_bounds", BASE / "verify_upper.py")
six = module_from_spec(spec)
spec.loader.exec_module(six)


def add_tangents(local, paths, cert, theta):
    q = 1/(1-theta)
    den = cert["test_denominator"]
    assert type(den) is int and den > 0
    down = [q*six.power.bound(Fraction(j, den), q-1, False) for j in range(den+1)]
    up = [(q-1)*six.power.bound(Fraction(j, den), q, True) for j in range(den+1)]
    maps = (range(six.STATES), *six.power.geometry(paths))
    for mask1, mask2, units, values in cert["tests"]:
        assert all(type(v) is int for v in (mask1, mask2, units)) and units > 0
        assert 0 < mask1 < 64 and 0 < mask2 < 64
        assert len(values) == six.STATES and all(type(v) is int and 0 <= v <= den for v in values)
        w1, w2 = (sum(w for j, w in enumerate(six.WEIGHTS) if (mask >> j) & 1)
                  for mask in (mask1, mask2))
        cap = six.power.bound(w1*w2, q*theta, True)
        reward = [floor(units*x) for x in down]
        cost = [ceil(units*(x+cap)) for x in up]
        for transform, reverse, swap in zip(maps, (0, 1, 0, 1), (0, 0, 1, 1)):
            indices = []
            for b, c in product(range(6), repeat=2):
                u, v = (c, b) if swap else (b, c)
                if reverse:
                    u, v = 5-u, 5-v
                if (mask1 >> u) & (mask2 >> v) & 1:
                    indices.append(6*b+c)
            for state, row in enumerate(local):
                value = values[transform[state]]
                penalty, gain = cost[value], reward[value]
                for j in range(36):
                    row[j] -= penalty
                for j in indices:
                    row[j] += gain


def add_path_tangents(edges, local, paths, cert, theta):
    q = 1/(1-theta)
    den = cert["path_test_denominator"]
    assert type(den) is int and den > 0
    down = [q*six.power.bound(Fraction(j, den), q-1, False) for j in range(den+1)]
    up = [(q-1)*six.power.bound(Fraction(j, den), q, True) for j in range(den+1)]
    maps = (range(six.STATES), *six.power.geometry(paths))
    costs = [0]*six.STATES
    for mask1, mask2, units, values, selected in cert["path_tests"]:
        assert all(type(t) is int for t in (mask1, mask2, units))
        assert 0 < mask1 < 64 and 0 < mask2 < 64 and units > 0
        assert len(values) == six.STATES and all(type(t) is int and 0 <= t <= den for t in values)
        assert selected and selected == sorted(set(selected))
        assert all(type(s) is int and 0 <= s < six.STATES
                   and mask1 & (1 << (s//six.PATHS)) for s in selected)
        wg, wh = (sum(w for j, w in enumerate(six.WEIGHTS) if (mask >> j) & 1)
                  for mask in (mask1, mask2))
        cap = ceil(units*six.power.bound(wg, q*theta-1, True)*six.power.bound(wh, q*theta, True))
        reward = [floor(units*s) for s in down]
        base_cost = [ceil(units*s) for s in up]
        for transform, reverse, swap in zip(maps, (0, 1, 0, 1), (0, 0, 1, 1)):
            active = []
            for s, v in enumerate(values):
                t = transform[s]
                costs[t] += base_cost[v]
                if reward[v]:
                    active.append((t, reward[v]))
            targets = [transform[s] for s in selected]
            for s in targets:
                costs[s] += cap
            for b in range(6):
                if not mask2 & (1 << b):
                    continue
                table = edges[5-b if reverse else b]
                if swap:
                    for s in targets:
                        start = s*six.STATES
                        for t, delta in active:
                            table[start+t] += delta
                else:
                    for t, delta in active:
                        start = t*six.STATES
                        for s in targets:
                            table[start+s] += delta
    for value, row in zip(costs, local):
        for j in range(36):
            row[j] -= value


def score_tables(cert, d, *, data=None):
    if data is None:
        data = json.loads((BASE / "certificate.json").read_text())
    features = six.power.read_gzip(BASE / "features.json.gz")
    old = six.power.read_gzip(ROOT / "rho3-hereditary-cycles-2026-12-03" / "upper.json.gz")
    assert Fraction(3, 2) < d < 2 and six.power.UNIT == 10**14 and sum(six.WEIGHTS) == 1
    data["exponent"], data["bin_terms"] = str(d), cert["bin_terms"]
    assert features["feature_scale"] == old["feature_scale"]
    if "bin_feature_changes" in cert:
        shifts = cert["bin_feature_changes"]
        assert len(shifts) == len(six.WEIGHTS)
        assert all(len(row) == 5 and all(type(v) is int for v in row) for row in shifts)
        for state, row in enumerate(features["features"]):
            for j, value in enumerate(shifts[state//six.PATHS]):
                row[j] += value
    for changes in (old["changes"], cert["changes"]):
        for i, j, delta in changes:
            assert all(type(v) is int for v in (i, j, delta))
            assert 0 <= i < six.STATES and 5 <= j < 22
            features["features"][i][j] += delta
    paths = six.power.paths()
    assert len(paths) == six.PATHS
    edges, local, _ = six.make_tables(data, d, features, paths)
    add_tangents(local, paths, cert, d/3)
    if cert.get("path_tests"):
        add_path_tangents(edges, local, paths, cert, d/3)
    return edges, local, paths


def verify(cert_file=HERE / "upper.json.gz"):
    cert = six.power.read_gzip(cert_file)
    data = json.loads((BASE / "certificate.json").read_text())
    d = Fraction(cert["exponent"])
    edges, local, paths = score_tables(cert, d, data=data)
    best, count = six.minimum(edges, local, paths)
    assert (best, count) == six.independent_minimum(edges, local)
    assert count == 139_207_960 and best > 0, (best, count)
    print("Exponent", d, "pair tests", len(data["pair_tests"]),
          "conditional moment tests", len(cert["tests"]), len(cert.get("path_tests", [])))
    print("Path triples", count, "minimum score", best, "/", six.power.UNIT, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
