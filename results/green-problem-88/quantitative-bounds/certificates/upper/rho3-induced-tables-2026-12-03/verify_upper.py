"""Check the second variation with two state-dependent means of opposite signs."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from math import lcm
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "rho3-matched-triples-2026-12-03"
spec = spec_from_file_location("one_path_test", PREVIOUS / "verify_upper.py")
previous = module_from_spec(spec)
spec.loader.exec_module(previous)
six = previous.six


def add_signed_means(edges, paths, records, d):
    size = six.STATES
    common = lcm(*(w.denominator for w in six.WEIGHTS))
    numerators = [int(w * common) for w in six.WEIGHTS]
    bins = [s // six.PATHS for s in range(size)]
    r = 3/d - 1
    denominator = r.denominator * (64 * common)**2
    raw = [[0] * size for _ in range(size)]

    def centered(row):
        mean = sum(w*v for w, v in zip(numerators, row))
        return [common*row[b] - mean for b in bins]

    for (a, b, c, u, v), units in records:
        assert type(units) is int and units > 0
        assert len(a) == len(b) == len(c) == six.BINS and len(u) == len(v) == size
        assert all(type(x) is int for row in (a, b, c, u, v) for x in row)
        assert min(u) >= 0 and min(v) >= 0
        f = [x + common*w for x, w in zip(centered(a), u)]
        g = [x - common*w for x, w in zip(centered(b), v)]
        h = centered(c)
        cross = 2 * units * r.denominator
        for s, row in enumerate(raw):
            x, y, z = f[s], g[s], h[s]
            cost = units * r.numerator * (x*x + y*y + z*z)
            fx, gy, hz = cross*x, cross*y, cross*z
            raw[s] = [p + fx*j + gy*k + hz*i - cost for p, i, j, k in zip(row, f, g, h)]

    reverse, swap, both = six.power.geometry(paths)
    for s, row in enumerate(raw):
        rotated = raw[reverse[s]]
        for t, value in enumerate(row):
            bonus = (value + rotated[reverse[t]] + raw[swap[t]][swap[s]]
                     + raw[both[t]][both[s]]) // denominator
            index = size*s + t
            for edge in edges:
                edge[index] += bonus


def verify(path):
    cert = six.power.read_gzip(path)
    base = six.power.read_gzip(PREVIOUS / "upper.json.gz")
    base.update(exponent=cert["exponent"], potential=cert["potential"])
    d = Fraction(cert["exponent"])
    edges, local, paths, pair_count = previous.score_tables(base)
    add_signed_means(edges, paths, cert["records"], d)
    result = six.minimum(edges, local, paths)
    assert result == six.independent_minimum(edges, local)
    print("Exponent, pair tests, opposite-mean tests", d, pair_count, len(cert["records"]))
    print("Lower-rounded score in units of 1e-14, path triples", *result)
    assert result[0] > 0 and result[1] == 139_207_960


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify(Path(sys.argv[1]) if len(sys.argv) == 2 else HERE / "upper.json.gz")
