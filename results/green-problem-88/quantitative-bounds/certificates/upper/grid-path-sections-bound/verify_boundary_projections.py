"""Direct certificate with a joint bound on the three sets of split pairs."""

from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "rho3-localization-2026-12-03"))
import verify_power as power


def boundary_edge_bound(k):
    # A graph with a triangle loses at most 3j edges when its vertices are
    # removed from parts of size j. A triangle-free graph has at most 2j^2.
    bound = 0
    for j in range(1, k + 1):
        bound = max(2 * j**2, bound + 3 * j)
    return bound


def verify(use_joint=False):
    if use_joint:
        sys.path.insert(0, str(ROOT / "rho3-type-regularization-2026-12-03"))
        import verify_upper as joint

        exponent = Fraction("1.8862633")
        certificate = power.read_gzip(joint.HERE / "upper-certificate.json.gz")
        expected_raw = Fraction(45111, 100_000_000_000_000)
        expected_tests = 18
    else:
        exponent = Fraction("1.8862729")
        certificate = power.read_gzip(power.HERE / "power-certificate.json.gz")
        expected_raw = Fraction(14067, 25_000_000_000_000)
        expected_tests = 128
    old = json.loads((power.BASE / "path-caps.json").read_text())
    counts = old["bin_counts"]
    assert power.Q == 6 and len(counts) == power.Q and counts == counts[::-1]
    weights = [Fraction(c, sum(counts)) for c in counts]
    assert min(weights) > Fraction(1, 6000)
    routes = power.paths()
    assert len(routes) == 252
    symmetries = power.geometry(routes)
    if use_joint:
        edges = joint.gram_edges(certificate, exponent, weights, old, symmetries, len(routes))
    else:
        edges = power.gram_edges(exponent, weights, old, symmetries, len(routes))
    local = power.local_scores(certificate, weights, symmetries, len(routes), exponent)
    if use_joint:
        # Two atoms split equally at the first boundary. The curve in the
        # first direction can take the lower-right corner in this tie.
        path_ids = (115, 101, 196)
        assert {(0, 0), (1, 0), (1, 1)} <= set(routes[path_ids[0]])
        assert {(0, 0), (1, 0)} <= set(routes[path_ids[1]])
        assert {(0, 0), (0, 1)} <= set(routes[path_ids[2]])
        corner_scores = []
        for y in (0, 1):
            for z in (0, 1):
                bins = (0, y, z)
                states = [b * len(routes) + path for b, path in zip(bins, path_ids)]
                score = sum(edges[states[i]][states[(i + 1) % 3]]
                            + local[states[i]][power.Q * bins[(i + 1) % 3] + bins[(i + 2) % 3]]
                            for i in range(3))
                corner_scores.append(score)
        assert sum(corner_scores) < 0
        print("Four equally likely split-corner score bounds in table units", corner_scores)
    penalty = Fraction(9, 20000)
    assert (power.UNIT * penalty).denominator == 1
    raw, triples = power.minimum(edges, local, routes, int(power.UNIT * penalty))
    marked_edges = boundary_edge_bound(power.Q - 1)
    point = power.atom_bound(exponent)
    gap = raw - penalty * Fraction(marked_edges, 4) * point
    assert triples == 388_812_108 and len(certificate["tests"]) == expected_tests
    assert marked_edges == 50 and point == Fraction(3, 40_000_000)
    assert raw == expected_raw
    assert gap == expected_raw - Fraction(27, 64_000_000_000) and gap > 0
    print("Exponent", exponent, "states with boundary misses", triples)
    print("Marked pair bound", marked_edges, "single-point bound", point)
    print("Pointwise lower bound", raw, "direct margin", gap)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact checks.")
    verify(use_joint="--joint" in sys.argv[1:])
