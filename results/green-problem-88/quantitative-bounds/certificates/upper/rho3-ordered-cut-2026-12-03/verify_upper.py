"""Recompute both six-bin enumerations with the new rational feature table."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import floor, lcm
from pathlib import Path
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "rho3-quantile-envelope-2026-12-03"
spec = spec_from_file_location("quantile_verifier", PREVIOUS / "verify.py")
quantile = module_from_spec(spec)
spec.loader.exec_module(quantile)


def gram_edges(data, d, features, weights, symmetries):
    from verify_quantile import dot, multiply_row, positive_definite

    a, b, scale = data["diagonal"], data["forward"], data["matrix_scale"]
    assert type(scale) is int and scale > 0 and len(a) == len(b) == 22
    assert all(len(row) == 22 and all(type(x) is int for x in row) for row in a+b)
    r = 3/d-1
    def block_matrix(columns, diagonal, forward):
        items = [(i, j) for i in range(3) for j in columns]
        return [[diagonal*a[u][v] if i == j else forward*(
                    b[u][v] if (j-i) % 3 == 1 else b[v][u])
                 for j, v in items] for i, u in items]
    positive_definite(block_matrix(range(22), 1, 1))
    positive_definite(block_matrix(range(5, 22), r.numerator, -r.denominator))

    previous = json.loads((quantile.power.BASE / "path-caps.json").read_text())
    rows, unit = features["features"], features["feature_scale"]
    assert all(row[:5] == rows[i//252*252][:5] for i, row in enumerate(rows))
    means = [sum(w*rows[i*252][j] for i, w in enumerate(weights))/unit for j in range(5)]
    means += [Fraction(x, previous["path_center_scale"]) for x in previous["path_centers"]]
    common = lcm(unit, *(v.denominator for v in means))
    center = [int(v*common) for v in means]
    points = [[x*(common//unit)-m for x, m in zip(row, center)] for row in rows]
    assert all(sum(weights[i]*points[i*252][j] for i in range(6)) == 0 for j in range(5))
    raw = []
    for u in points:
        forward = multiply_row(u, b)
        square = r.numerator*dot(multiply_row(u, a), u)
        raw.append([2*r.denominator*dot(forward, v)-square for v in points])
    reverse, transpose, both = symmetries
    denom = 4*r.denominator*scale*common**2
    return [[(value+raw[reverse[i]][reverse[j]]+raw[transpose[j]][transpose[i]]
              +raw[both[j]][both[i]])*quantile.power.UNIT//denom
             for j, value in enumerate(row)] for i, row in enumerate(raw)]


def score_tables(data, d, features, base):
    from verify_conditioned_variance import add_probes

    weighted_dir = HERE.parent / "rho3-balanced-packing-2026-12-03"
    spec = spec_from_file_location("weighted_box_tests", weighted_dir / "verify_upper.py")
    weighted = module_from_spec(spec)
    spec.loader.exec_module(weighted)
    counts = [16693, 16652, 16655, 16655, 16652, 16693]
    weights = [Fraction(x, sum(counts)) for x in counts]
    routes = quantile.power.paths()
    assert len(routes) == 252
    symmetries = quantile.power.geometry(routes)
    edges = gram_edges(data, d, features, weights, symmetries)
    local = [[0]*36 for _ in range(len(edges))]
    probes = quantile.power.read_gzip(HERE.parent / "grid-path-sections-bound/two-path-probes.json.gz")
    coefficients = data["probes"]
    assert len(coefficients) == len(probes["probes"])
    assert all(type(x) is int and x >= 0 for x in coefficients)
    probes["probes"] = [[k, h, f] for k, (_, h, f) in zip(coefficients, probes["probes"]) if k]
    probes["coefficient_scale"] = base["coefficient_scale"]
    probes["bin_terms"] = data["bin_terms"]
    assert len(probes["bin_terms"]) == 6 and all(type(x) is int for x in probes["bin_terms"])
    if probes["probes"]:
        add_probes(edges, local, probes, counts, symmetries, 3/d-1, 252)
    else:
        offset = probes["bin_terms"]
        average = sum(w*v for w, v in zip(weights, offset))
        for i in range(len(local)):
            value = floor(quantile.power.UNIT*(average-offset[i//252])/base["coefficient_scale"])
            local[i] = [value]*36
    weighted.weighted_tests(local, base, weights, symmetries, 252, d)
    return edges, local, routes, counts


def verify(exponent=None, certificate_path=None):
    path = HERE / "certificate.json" if certificate_path is None else Path(certificate_path)
    data = json.loads(path.read_text())
    d = Fraction(data["exponent"] if exponent is None else exponent)
    assert Fraction(3, 2) < d < 2
    base = quantile.power.read_gzip(HERE.parent / "grid-path-sections-bound/weighted-boundary-certificate.json.gz")
    assert base["original_indicators"] is False and base["coefficient_scale"] == 10**18
    coefficients = data["weights"]
    assert len(coefficients) == len(base["tests"])
    assert all(type(x) is int and x >= 0 for x in coefficients)
    base["tests"] = [[a, *row[1:]] for a, row in zip(coefficients, base["tests"]) if a]
    base["probe_coefficients"] = data["probes"]
    base["bin_terms"] = data["bin_terms"]
    features = quantile.path_features(base)
    with gzip.open(HERE / "path-increments.json.gz", "rt") as stream:
        additions = json.load(stream)
    scale = additions["scale"]
    factor, remainder = divmod(scale, features["feature_scale"])
    assert remainder == 0 and factor > 0
    assert len(additions["rows"]) == len(features["features"]) == 1512
    features["feature_scale"] = scale
    for row, change in zip(features["features"], additions["rows"]):
        assert len(change) == 17 and all(type(x) is int for x in change)
        row[:] = [factor*x + dx for x, dx in zip(row, [0]*5 + change)]
    edges, local, routes, counts = score_tables(data, d, features, base)
    weights = [Fraction(x, sum(counts)) for x in counts]
    reward, penalty, total = quantile.box_scores(data, weights, routes, d/3)
    for i, row in enumerate(local):
        for y, z in product(range(6), repeat=2):
            row[6*y+z] += floor(reward[i//252, y, z]-penalty[i])
    lower, count = quantile.power.minimum(edges, local, routes)
    assert (lower, count) == quantile.exhaustive_minimum(edges, local)
    assert count == 139_207_960 and quantile.power.UNIT == 10**14
    print("exponent", d, "path triples", count, "minimum in units of 10^-14",
          lower*quantile.power.UNIT, flush=True)
    r = 3/d-1
    coarse, fine, cutoff = Fraction(1, 300), Fraction(1, 5000), Fraction(189, 500)
    bound = quantile.power.bound
    assert bound(coarse, 2-d, False) > (1+coarse)/2
    assert cutoff >= r/(1+r) and (1+r)*cutoff**2-r*cutoff > coarse
    assert bound(fine, 2-d, False) > cutoff
    atom = Fraction(1, 2**23)
    assert bound(fine, d, True) < atom < fine < min(weights)
    assert 10*bound(fine, d-1, True) < r
    q = 3/(3-d)
    loss = 75*atom*(total/quantile.power.UNIT + q*Fraction(sum(coefficients), base["coefficient_scale"]))
    margin = lower-loss
    print("boundary loss", loss, "margin", margin, float(margin), flush=True)
    assert margin > 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the integer checks.")
    if len(sys.argv) > 3:
        raise SystemExit("Usage: python3 verify_upper.py [exponent [certificate.json]]")
    verify(*sys.argv[1:])
