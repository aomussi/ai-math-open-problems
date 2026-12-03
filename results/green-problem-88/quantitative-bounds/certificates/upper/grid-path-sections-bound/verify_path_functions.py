"""Verify a direct exponent bound with site-dependent functions of the six-bin paths."""

from fractions import Fraction
from pathlib import Path

from verify_split_averages import power, scores


HERE = Path(__file__).resolve().parent


def path_features(certificate):
    features = power.read_gzip(power.BASE / "path-features.json.gz")
    changes = certificate["path_changes"]
    bin_changes = certificate["bin_feature_changes"]
    assert features["feature_scale"] == certificate["feature_scale"] == 10**9
    assert len(changes) == len(features["features"]) == 1512
    assert len(bin_changes) == 6
    assert all(len(row) == 5 and all(type(v) is int for v in row) for row in bin_changes)
    for i, (row, delta) in enumerate(zip(features["features"], changes)):
        assert len(row) == 22 and len(delta) == 17 and all(type(v) is int for v in delta)
        row[:5] = [old+change for old, change in zip(row[:5], bin_changes[i//252])]
        row[5:] = [old+change for old, change in zip(row[5:], delta)]
    return features


def verify(certificate):
    d = Fraction(certificate["exponent"])
    assert Fraction(3, 2) < d < 2
    # The largest marginal M satisfies M^(2-d) < u <= (1+M)/2 and
    # (1+r)u^2-r*u <= M. Concavity gives the first improvement from M < 1.
    r = 3/d-1
    first, second, root = Fraction(1,300), Fraction(1,5000), Fraction(189,500)
    assert power.bound(first, 2-d, False) > (1+first)/2
    assert root >= r/(1+r) and (1+r)*root**2-r*root >= first
    assert power.bound(second, 2-d, False) > root
    atom_cap = Fraction(1, 2**23)
    assert power.bound(second, d, True) < atom_cap

    edges, local, routes, counts = scores(d, path_features(certificate))
    assert min(Fraction(v, sum(counts)) for v in counts) > second
    shifts = certificate["bin_shift_units"]
    assert len(shifts) == len(counts) and all(type(v) is int for v in shifts)
    weighted = sum(a*b for a,b in zip(counts, shifts))
    corrections = [(weighted-v*sum(counts))//sum(counts) for v in shifts]
    for i, row in enumerate(local):
        row[:] = [v+corrections[i//len(routes)] for v in row]

    penalty = Fraction(1,2000)
    assert (penalty*power.UNIT).denominator == 1
    lower, triples = power.minimum(edges, local, routes, int(penalty*power.UNIT))
    assert triples == 388_812_108
    # Five boundaries per axis. Each pair of split coordinates specifies at most
    # one underlying point. At such a point the cheaper omitted corner has mass <= 1/4.
    expected_misses = Fraction(75, 4)*atom_cap
    margin = lower-penalty*expected_misses
    print("Exponent", d, "triples", triples, "pointwise penalized lower bound", lower, flush=True)
    print("Maximum point mass", atom_cap, "expected score lower bound", margin, flush=True)
    assert margin > 0
    return lower, margin


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact verification")
    record = power.read_gzip(HERE / "path-function-certificate.json.gz")
    assert Fraction(record["exponent"]) == Fraction(943091, 500000)
    result = verify(record)
    assert result == (Fraction(24321, 10**13), Fraction(861479181, 655360000000000000))
