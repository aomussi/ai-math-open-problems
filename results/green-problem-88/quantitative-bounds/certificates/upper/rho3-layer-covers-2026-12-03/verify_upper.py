"""Verify the six-bin certificate using nonnegative test functions on both bin axes."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import floor
from pathlib import Path
import json
import sys


HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "rho3-layer-orders-2026-12-03"
spec = spec_from_file_location("conditional_tables", PREVIOUS / "verify_upper.py")
prior = module_from_spec(spec)
spec.loader.exec_module(prior)
six = prior.six


def replace_units(records, position, units):
    assert len(records) == len(units)
    assert all(type(v) is int and v >= 0 for v in units)
    for row, value in zip(records, units):
        row[position] = value
    return [r for r in records if r[position]]


def add_functions(local, paths, cert, d):
    q, p = 1/(1-d/3), 3/d
    potential = cert["potential"]
    assert len(potential) == 6 and all(type(v) is int for v in potential)
    center = sum(v*w for v, w in zip(potential, six.WEIGHTS))
    for state, row in enumerate(local):
        for j in range(36):
            row[j] += floor(potential[state//six.PATHS]-center)
    prob = [six.power.bound(Fraction(i, 32), p, True) for i in range(33)]
    gain = [q*six.power.bound(Fraction(i, 64), q-1, False) for i in range(65)]
    cost = [(q-1)*six.power.bound(Fraction(i, 64), q, True) for i in range(65)]
    maps = (range(six.STATES), *six.power.geometry(paths))
    for g, h, v, units in cert["tests"]:
        assert type(units) is int and units > 0
        assert all(len(vec) == 6 and all(type(a) is int and 0 <= a <= 32 for a in vec) for vec in (g,h))
        assert len(v) == six.STATES and all(type(a) is int and 0 <= a <= 64 for a in v)
        cap = 1
        for vec in (g, h):
            cap *= min(Fraction(1), sum(w*prob[a] for w, a in zip(six.WEIGHTS, vec)))
        norm = six.power.bound(cap, q/p, True)
        # Round a complete pointwise lower bound. There are only 65 possible tangency heights.
        table = [[floor(units*(gain[t]*g[b]*h[c]/1024-cost[t]-norm))
                  for b, c in product(range(6), repeat=2)] for t in range(65)]
        for action, reverse, swap in zip(maps, (0, 1, 0, 1), (0, 0, 1, 1)):
            order = []
            for b, c in product(range(6), repeat=2):
                u, w = (c, b) if swap else (b, c)
                order.append(35-(6*u+w) if reverse else 6*u+w)
            for s, row in enumerate(local):
                vals = table[v[action[s]]]
                for j, k in enumerate(order):
                    row[j] += vals[k]


def verify(filename=HERE / "upper.json.gz"):
    cert = six.power.read_gzip(filename)
    base = six.power.read_gzip(PREVIOUS / "upper.json.gz")
    data = json.loads((prior.BASE / "certificate.json").read_text())
    base["changes"].extend(cert.get("state_changes", []))
    if "bin_feature_changes" in cert:
        base["bin_feature_changes"] = cert["bin_feature_changes"]
    if "pair_units" in cert:
        data["pair_tests"] = replace_units(data["pair_tests"], -1, cert["pair_units"])
        base["tests"] = replace_units(base["tests"], 2, cert["bin_event_units"])
        base["path_tests"] = replace_units(base["path_tests"], 2, cert["path_event_units"])
    data["pair_tests"].extend([*event, units] for event, units in cert.get("extra_pairs", []))
    d = Fraction(cert["exponent"])
    edges, local, paths = prior.score_tables(base, d, data=data)
    add_functions(local, paths, cert, d)
    score, count = six.minimum(edges, local, paths)
    assert (score, count) == six.independent_minimum(edges, local)
    assert count == 139_207_960 and score > 0, (score, count)
    print("Exponent, active pair, bin, path and function tests", d, len(data["pair_tests"]),
          len(base["tests"]), len(base["path_tests"]), len(cert["tests"]))
    print("Path triples and minimum in units of 1e-14", count, score)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    if sys.argv[1:] == ["--functions"]:
        verify(HERE / "upper-functions.json.gz")
    elif not sys.argv[1:]:
        verify()
    else:
        raise SystemExit("Usage: verify_upper.py [--functions]")
