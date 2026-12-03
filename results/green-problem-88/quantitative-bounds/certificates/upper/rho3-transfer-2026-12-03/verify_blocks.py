"""Verify Cartesian blocks with possibly disconnected projections, using integers."""
import argparse
from fractions import Fraction
from itertools import accumulate
import json
from math import isqrt, prod
from pathlib import Path


BITS = 72
SCALE = 10**66


def ceildiv(a, b):
    return -(-a // b)


def power(n, den, exponent, upper):
    # For a base in (0,1), rounding the exponent down gives an upper bound.
    shift = exponent.numerator << BITS
    e = shift // exponent.denominator if upper else ceildiv(shift, exponent.denominator)
    assert 0 < e < (1 << BITS)
    divide = ceildiv if upper else lambda a, b: a // b
    x = divide(SCALE*n, den)
    value = SCALE
    for bit in reversed(range(BITS)):
        square = SCALE*x
        x = isqrt(square)
        if upper and x*x != square:
            x += 1
        if (e >> bit) & 1:
            value = divide(value*x, SCALE)
    return value


def verified_volumes(data):
    blocks, widths, den = data["blocks"], data["axis_widths"], data["denominator"]
    n = len(blocks)
    assert type(den) is int and den > 0 and n >= 2 and len(widths) == 3
    assert all(len(b) == 3 for b in blocks)
    assert all(all(type(w) is int and w > 0 for w in row) and sum(row) == den
               for row in widths)
    overlap, above, below, lengths = [], [], [], []
    fragments = []
    for d, row in enumerate(widths):
        size = len(row)
        cum = list(accumulate(row, initial=0))
        incidence = [0]*size
        starts, ends, weight = [], [], []
        for e, block in enumerate(blocks):
            ranges = block[d]
            assert ranges
            previous = -1
            total = 0
            for a, b in ranges:
                assert type(a) is int and type(b) is int and 0 <= a < b <= size
                assert previous <= a
                previous = b
                total += cum[b]-cum[a]
                for j in range(a, b):
                    incidence[j] |= 1 << e
            starts.append(ranges[0][0])
            ends.append(ranges[-1][1])
            weight.append(total)
        lengths.append(weight)
        fragments.append(sum(any(v[1] < w[0] for v, w in zip(block[d], block[d][1:]))
                             for block in blocks))
        hits = []
        for block in blocks:
            s = 0
            for a, b in block[d]:
                for j in range(a, b):
                    s |= incidence[j]
            hits.append(s)
        overlap.append(hits)
        start_masks, end_masks = [0]*(size+1), [0]*(size+1)
        for e, (a, b) in enumerate(zip(starts, ends)):
            start_masks[a] |= 1 << e
            end_masks[b] |= 1 << e
        for j in reversed(range(size)):
            start_masks[j] |= start_masks[j+1]
        for j in range(1, size+1):
            end_masks[j] |= end_masks[j-1]
        above.append([start_masks[b] for b in ends])
        below.append([end_masks[a] for a in starts])
    all_bits = (1 << n)-1
    pairs = 0
    for e in range(n):
        disjoint = ~(overlap[0][e] | overlap[1][e] | overlap[2][e])
        allowed = disjoint
        for masks in (above, below):
            a, b, c = [axis[e] for axis in masks]
            allowed |= (a & b) | (b & c) | (a & c)
        later = all_bits ^ ((1 << (e+1))-1)
        assert allowed & later == later, (e, (later & ~allowed).bit_length()-1)
        pairs += (allowed & later).bit_count()
    assert pairs == n*(n-1)//2
    volumes = [prod(x) for x in zip(*lengths)]
    assert all(0 < v < den**3 for v in volumes)
    return volumes, den**3, pairs, fragments


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("lower", type=Fraction)
    parser.add_argument("upper", type=Fraction)
    args = parser.parse_args()
    assert 0 < args.lower < args.upper < 3
    volumes, den, pairs, fragments = verified_volumes(json.loads(args.input.read_text()))
    lower = sum(power(v, den, args.lower/3, False) for v in volumes)
    upper = sum(power(v, den, args.upper/3, True) for v in volumes)
    assert upper < SCALE < lower, (lower-SCALE, SCALE-upper)
    print("blocks", len(volumes), "verified pairs", pairs, "disconnected projections", fragments)
    print("lower and upper integer margins", lower-SCALE, SCALE-upper, "at scale", SCALE)
    print("root, multiplied by 3, in", args.lower, args.upper)


if __name__ == "__main__":
    main()
