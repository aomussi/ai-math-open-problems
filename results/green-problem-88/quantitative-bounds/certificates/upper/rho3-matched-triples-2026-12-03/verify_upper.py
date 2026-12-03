"""Apply centered bin tests with an arbitrary real response on the third path."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import lcm
from pathlib import Path
import json
import sys


HERE = Path(__file__).resolve().parent
source = HERE.parent / "rho3-layer-covers-2026-12-03" / "verify_upper.py"
spec = spec_from_file_location("path_score", source)
scoring = module_from_spec(spec)
spec.loader.exec_module(scoring)
six = scoring.six


def add_covariance(local, paths, d, tests):
    common = lcm(*(v.denominator for v in six.WEIGHTS))
    probabilities = [int(v*common) for v in six.WEIGHTS]
    r = 3/d-1
    num, den = r.numerator, r.denominator
    size = six.STATES
    divisor = den*(128*common)**2
    bi = [[0]*6 for _ in range(6)]
    first = [[0]*6 for _ in range(size)]
    second = [[0]*6 for _ in range(size)]
    cost = [0]*size
    for g0, k0, response, units in tests:
        assert type(units) is int and units > 0
        assert len(g0) == len(k0) == 6 and len(response) == size
        assert all(type(v) is int for row in (g0, k0, response) for v in row)
        def center(row):
            mean = sum(v*w for v, w in zip(row, probabilities))
            return [v*common-mean for v in row]
        g, k = center(g0), center(k0)
        for b, c in product(range(6), repeat=2):
            bi[b][c] += units*(2*den*g[b]*k[c]-num*(g[b]**2+k[c]**2))
        for s, u0 in enumerate(response):
            u = u0*common
            cost[s] -= units*num*u**2
            cross = 2*units*den*u
            for b in range(6):
                first[s][b] += cross*g[b]
                second[s][b] += cross*k[b]
    maps = (range(size), *six.power.geometry(paths))
    for s, row in enumerate(local):
        for j, (b, c) in enumerate(product(range(6), repeat=2)):
            total = 0
            for perm, (v, w) in zip(maps, ((b, c), (5-b, 5-c), (c, b), (5-c, 5-b))):
                t = perm[s]
                total += bi[v][w] + first[t][v] + second[t][w] + cost[t]
            row[j] += total//divisor


def score_tables(cert):
    base = six.power.read_gzip(scoring.PREVIOUS / "upper.json.gz")
    data = json.loads((scoring.prior.BASE / "certificate.json").read_text())
    base["changes"].extend(cert["state_changes"])
    base["bin_feature_changes"] = cert["bin_feature_changes"]
    data["pair_tests"] = scoring.replace_units(data["pair_tests"], -1, cert["pair_units"])
    base["tests"] = scoring.replace_units(base["tests"], 2, cert["bin_event_units"])
    base["path_tests"] = scoring.replace_units(base["path_tests"], 2, cert["path_event_units"])
    data["pair_tests"].extend([*event, units] for event, units in cert["extra_pairs"])
    d = Fraction(cert["exponent"])
    edges, local, paths = scoring.prior.score_tables(base, d, data=data)
    scoring.add_functions(local, paths, cert, d)
    add_covariance(local, paths, d, cert["covariance"])
    return edges, local, paths, len(data["pair_tests"])


def verify(filename):
    cert = six.power.read_gzip(filename)
    d = Fraction(cert["exponent"])
    edges, local, paths, pair_count = score_tables(cert)
    result = six.minimum(edges, local, paths)
    assert result == six.independent_minimum(edges, local)
    print("Exponent, pair tests, covariance tests", d, pair_count, len(cert["covariance"]))
    print("Minimum in units of 1e-14, path triples", *result, flush=True)
    assert result[0] > 0 and result[1] == 139_207_960


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    if sys.argv[1:] == ["--covariance"]:
        verify(HERE / "upper-covariance.json.gz")
    elif not sys.argv[1:]:
        verify(HERE / "upper.json.gz")
    else:
        raise SystemExit("Usage: verify_upper.py [--covariance]")
