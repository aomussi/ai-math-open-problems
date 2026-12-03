"""Check the two Gram matrices and every allowed triple of six-bin paths."""

from fractions import Fraction
from math import lcm
from pathlib import Path
import json
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "rho3-localization-2026-12-03"))
import verify_power as path_checks


def gram_edges(cert, d, weights, previous, symmetries, path_count, features=None):
    a, b = cert["diagonal"], cert["forward"]
    dim, known = 22, 5
    assert len(a) == len(b) == dim
    assert all(len(row) == dim and all(type(x) is int for x in row) for row in a + b)
    assert path_checks.check_matrices(a, b, known) == (66, 51)
    if features is None:
        features = path_checks.read_gzip(path_checks.BASE / "path-features.json.gz")
    scale, rows = features["feature_scale"], features["features"]
    assert len(rows) == 6 * path_count and all(len(row) == dim for row in rows)
    assert all(row[:known] == rows[i//path_count*path_count][:known] for i, row in enumerate(rows))
    centers = [sum(w*rows[i*path_count][j] for i, w in enumerate(weights))/scale
               for j in range(known)]
    centers += [Fraction(v, previous["path_center_scale"]) for v in previous["path_centers"]]
    assert len(centers) == dim
    common = lcm(scale, *(c.denominator for c in centers))
    shifts = [int(c*common) for c in centers]
    points = [[x*(common//scale)-c for x, c in zip(row, shifts)] for row in rows]
    assert all(sum(w*points[i*path_count][j] for i, w in enumerate(weights)) == 0
               for j in range(known))
    r = 3/d - 1
    assert r >= Fraction(37, 63)
    matrix_scale = cert["matrix_scale"]
    assert type(matrix_scale) is int and matrix_scale > 0
    raw = []
    for u in points:
        forward = path_checks.multiply_row(u, b)
        diagonal = r.numerator*path_checks.dot(path_checks.multiply_row(u, a), u)
        raw.append([2*r.denominator*path_checks.dot(forward, v)-diagonal for v in points])
    reverse, transpose, both = symmetries
    divisor = 4*r.denominator*matrix_scale*common**2
    return [[((score + raw[reverse[i]][reverse[j]] + raw[transpose[j]][transpose[i]]
               + raw[both[j]][both[i]])*path_checks.UNIT)//divisor
             for j, score in enumerate(row)] for i, row in enumerate(raw)]


def verify(path):
    cert = path_checks.read_gzip(path)
    d = Fraction(cert["exponent"])
    assert Fraction(3, 2) < d < 2
    previous = json.loads((path_checks.BASE / "path-caps.json").read_text())
    w = [Fraction(x, sum(previous["bin_counts"])) for x in previous["bin_counts"]]
    assert len(w) == 6 and w == w[::-1] and min(w) > Fraction(1, 6000)
    paths = path_checks.paths()
    assert len(paths) == 252
    symmetries = path_checks.geometry(paths)
    edges = gram_edges(cert, d, w, previous, symmetries, len(paths))
    local = path_checks.local_scores(cert, w, symmetries, len(paths), d)
    lower, count = path_checks.minimum(edges, local, paths)
    assert count == 139_207_960 and lower > 0
    print("exponent", d, "dimensions", (66, 51), "conditional tests", len(cert["tests"]), flush=True)
    print("admissible triples", count, "score at least", lower, flush=True)
    penalty = Fraction(9, 20000)
    extended, count = path_checks.minimum(edges, local, paths, int(path_checks.UNIT*penalty))
    gap = extended - penalty*Fraction(75, 4)*path_checks.atom_bound(d)
    assert count == 388_812_108
    print("triples including missed corners", count, "direct gap at least", gap, flush=True)
    assert gap > 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    verify(Path(sys.argv[1]) if len(sys.argv) == 2 else HERE / "upper-certificate.json.gz")
