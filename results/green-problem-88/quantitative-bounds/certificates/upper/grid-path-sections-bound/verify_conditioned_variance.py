"""Rational proof of the grid bound using two path functions and a bin function."""

from fractions import Fraction
import json
from operator import mul
from pathlib import Path
import sys

from verify_boundary_projections import boundary_edge_bound, power, ROOT

sys.path.insert(0, str(ROOT / "rho3-type-regularization-2026-12-03"))
import verify_upper as joint


def add_probes(edges, local, certificate, counts, symmetries, r, length):
    q = len(counts)
    states = q*length
    reverse, transpose, both = symmetries
    total = sum(counts)
    scale, coeff = certificate["feature_scale"], certificate["coefficient_scale"]
    offset = certificate["bin_terms"]
    assert all(type(v) is int for v in [scale, coeff, *offset]) and scale > 0 and coeff > 0
    assert len(offset) == q
    probes = certificate["probes"]
    assert probes
    centered = []
    for k, h, f in probes:
        assert type(k) is int and k > 0 and len(h) == q and len(f) == states
        assert all(type(v) is int for v in h+f)
        mean_numerator = sum(map(mul, counts, h))
        centered.append([v*total-mean_numerator for v in h])
    # The bin variables have exact mean zero. The path means are unrestricted.
    assert all(sum(map(mul, counts, v)) == 0 for v in centered)
    alpha = Fraction(89, 100)
    assert 0 < r < 1 and 2*alpha**2 < 1+r
    functions = list(zip(*(f for _, _, f in probes)))
    weighted = [[k*v for v, (k, _, _) in zip(row, probes)] for row in functions]
    by_bin = list(zip(*centered))
    squares = [sum(k*v*v for v, (k, _, _) in zip(h, probes)) for h in by_bin]
    mixed = [[sum(map(mul, row, h)) for h in by_bin] for row in weighted]
    gram = [[0]*states for _ in range(states)]
    for i, row in enumerate(weighted):
        for j in range(i+1):
            gram[j][i] = gram[i][j] = sum(map(mul, row, functions[j]))

    unit = power.UNIT
    den = 3*coeff*scale**2*r.denominator
    for i, edge in enumerate(edges):
        v, v_rev = gram[i], gram[reverse[i]]
        for j in range(states):
            edge[j] += (unit*r.numerator*(v[transpose[j]]+v_rev[both[j]]))//den

    def raw(i, y, z):
        b, t = i//length, transpose[i]
        linear = 2*alpha.numerator*r.denominator*total*(mixed[i][z]+mixed[t][y])
        quadratic = r.numerator*alpha.denominator*(
            total**2*(gram[i][i]+gram[t][t]) + squares[b])
        return linear-quadratic

    local_den = 2*den*total**2*alpha.denominator
    mean_offset = sum(map(mul, counts, offset))
    for i, rows in enumerate(local):
        correction = unit*(mean_offset-total*offset[i//length])//(coeff*total)
        for y in range(q):
            for z in range(q):
                combined = raw(i,y,z)+raw(reverse[i],q-1-y,q-1-z)
                rows[q*y+z] += (unit*combined)//local_den + correction


def verify(path):
    c = power.read_gzip(path)
    d = Fraction(c["exponent"])
    assert Fraction(3, 2) < d < 2
    base = power.read_gzip(joint.HERE / "upper-certificate.json.gz")
    previous = json.loads((power.BASE / "path-caps.json").read_text())
    counts = previous["bin_counts"]
    weights = [Fraction(v, sum(counts)) for v in counts]
    assert len(weights) == 6 and weights == weights[::-1] and min(weights) > Fraction(1,6000)
    routes = power.paths()
    assert len(routes) == 252
    symmetry = power.geometry(routes)
    edges = joint.gram_edges(base, d, weights, previous, symmetry, len(routes))
    # The new mean-zero bin potential replaces the one in the older score.
    local = power.local_scores(dict(base, bin_terms=[0]*6), weights, symmetry, len(routes), d)
    add_probes(edges, local, c, counts, symmetry, 3/d-1, len(routes))
    penalty = Fraction(9,20000)
    cost = penalty*power.UNIT
    assert cost.denominator == 1
    lower, covered = power.minimum(edges, local, routes, cost.numerator)
    assert covered == 388_812_108
    boundary = boundary_edge_bound(5)*power.atom_bound(d)/4
    assert boundary == Fraction(3,3_200_000)
    gap = lower-penalty*boundary
    print("Exponent",d,"extra variance probes",len(c["probes"]),"path triples",covered)
    print("All-triple lower bound",lower,"direct expectation margin",gap)
    assert gap > 0
    if "minimum_units" in c:
        assert lower*power.UNIT == c["minimum_units"]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact verification.")
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("two-path-probes.json.gz"))
