"""Sum the volumes of every leaf after an exact piecewise-constant change of axis weights."""

import argparse
from bisect import bisect_right
from fractions import Fraction
import gzip
from itertools import accumulate
import json
from math import prod
from pathlib import Path

from verify_packing import AXES, HERE, Packing, SCALE, geom


class AxisMeasure:
    def __init__(self, old_prefix, denominator, factor, density):
        # Each original symbol is divided into factor equal positive subintervals.
        sizes = [(hi-lo)*denominator//factor for lo, hi in zip(old_prefix, old_prefix[1:])]
        assert denominator % factor == 0 and 0 < factor
        assert len(density) == len(sizes)*factor and all(isinstance(v, int) and v > 0 for v in density)
        widths = [w for w in sizes for _ in range(factor)]
        self.ends = list(accumulate(widths, initial=0))
        self.sums = list(accumulate((w*d for w, d in zip(widths, density)), initial=0))
        self.density = density

    def integral(self, x):
        j = bisect_right(self.ends, x)-1
        if j == len(self.density):
            assert x == self.ends[j]
            return self.sums[j]
        return self.sums[j] + (x-self.ends[j])*self.density[j]

    def mass(self, pieces):
        return sum(self.integral(b)-self.integral(a) for a, b in pieces)

    def child_prefix(self, parent, width, knots, reverse):
        # Each entry integrates the reweighted parent up to the corresponding inner knot.
        unit = knots[-1]
        cuts = ((unit-v)*width for v in reversed(knots)) if reverse else (v*width for v in knots)
        sums = []
        j = offset = consumed = 0
        left, right = parent[j]
        at_left = self.integral(left)
        for cut in cuts:
            while cut > offset+right-left:
                offset += right-left
                consumed += self.integral(right)-at_left
                j += 1
                left, right = parent[j]
                at_left = self.integral(left)
            sums.append(consumed+self.integral(left+cut-offset)-at_left)
        assert sums[-1] == self.mass(parent)
        return [sums[-1]-v for v in reversed(sums)] if reverse else sums


class PowerTable:
    """On each dyadic mantissa bin a chord is a lower bound and a tangent an upper bound."""

    def __init__(self, den, exponent, upper):
        self.den = den
        self.exponent = exponent
        self.upper = upper
        self.bins = bins = 1 << 16
        self.values = [0]*(bins//2)
        self.values.extend(geom.standard.power(j, bins, exponent, upper)
                           for j in range(bins//2, bins))
        self.values.append(SCALE)
        self.powers = [SCALE]
        for shift in range(1, den.bit_length()+1):
            self.powers.append(geom.standard.power(1, 1 << shift, exponent, upper))

    def evaluate(self, num):
        den = self.den
        assert 0 < num < den
        shift = den.bit_length()-num.bit_length()
        u = num << shift
        if u > den:
            shift -= 1
            u >>= 1
        j, r = divmod(u*self.bins, den)
        val = self.values[j]
        if r:
            if self.upper:
                a, b = self.exponent.numerator, self.exponent.denominator
                val += geom.standard.ceildiv(val*a*r, b*j*den)
            else:
                val += (self.values[j+1]-val)*r//den
        product = self.powers[shift]*val
        return geom.standard.ceildiv(product, SCALE) if self.upper else product//SCALE


def weighted_volumes(packing, changes, specification):
    factor, atom_density = specification["subdivisions"], specification["marker_density"]
    assert factor > 0 and type(atom_density) is int and atom_density > 0
    measures = [AxisMeasure(packing.pref[i], packing.D, factor, specification["density"][i]) for i in AXES]
    totals = [m.sums[-1] for m in measures]
    for i, mass, _ in packing.markers:
        totals[i] += mass*packing.D*atom_density
    base = json.loads(geom.BASE.read_text())["blocks"]
    raw = [[b[i] for b in base] for i in AXES]
    by_parent = {}
    for (e, f), extra in changes.items():
        by_parent.setdefault(e, []).append((f, extra))

    def leaves():
        for e, parent in enumerate(packing.large):
            if e not in packing.refined:
                extra = changes.get((e, -1), (0, 0, 0))
                yield prod(measures[i].mass(parent[i])+extra[i]*atom_density for i in AXES)
                continue
            order, reverse = packing.refined[e]
            widths = []
            for i in AXES:
                k = order[i]
                prefix = measures[i].child_prefix(parent[i], packing.widths[e][i], packing.pref[k], reverse)
                axis_widths = [sum(prefix[b]-prefix[a] for a, b in pieces) for pieces in raw[k]]
                # Check the compressed-prefix calculation against placement in physical coordinates.
                for f in (0, e, packing.size-1):
                    assert axis_widths[f] == measures[i].mass(packing.place_axis(e, f, i))
                widths.append(axis_widths)
            for f, extra in by_parent.get(e, ()):
                for i in AXES:
                    widths[i][f] += extra[i]*atom_density
            for a, b, c in zip(*widths):
                yield a*b*c
        for axis, mass, box in packing.markers:
            yield mass*packing.D*atom_density*prod(measures[i].mass(box[i]) for i in AXES if i != axis)
    return prod(totals), leaves()


def verify(certificate, lower, upper=None):
    assert 0 < lower < (upper or 3) <= 3
    packing = Packing(json.loads((HERE / "packing-900.json").read_text()))
    changes, _, _ = packing.geometry()
    with gzip.open(certificate, "rt") as inp:
        den, volumes = weighted_volumes(packing, changes, json.load(inp))
    low_table = PowerTable(den, lower/3, False)
    high_table = PowerTable(den, upper/3, True) if upper else None
    low = high = count = 0
    least, greatest = den, 0
    for v in volumes:
        count += 1
        least, greatest = min(least, v), max(greatest, v)
        low += low_table.evaluate(v)
        if high_table:
            high += high_table.evaluate(v)
    assert count == 4_755_999 and low > SCALE, (count, low-SCALE)
    assert least*(1 << 172) > den and greatest*(1 << 13) < den
    print("Individually evaluated blocks", count, "lower pressure excess at scale 10^66", low-SCALE)
    print("All normalized volumes strictly between 2^-172 and 2^-13.")
    if high_table:
        assert high < SCALE, high-SCALE
        print("Upper pressure deficit at scale 10^66", SCALE-high)
    return count, low


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("lower", type=Fraction)
    parser.add_argument("upper", type=Fraction, nargs="?")
    args = parser.parse_args()
    verify(args.certificate, args.lower, args.upper)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    main()
