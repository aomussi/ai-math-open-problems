"""Check a rational change of axis measures on the 4,755,999 certified blocks."""

from bisect import bisect_left
from fractions import Fraction
import gzip
from itertools import accumulate, zip_longest
import json
from math import prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "rho3-balanced-packing-2026-12-03"))
import verify_lower as base


class AtomMeasure:
    """Each integer location represents mass on the physical cell [x,x+1)."""

    mass = base.AxisMeasure.mass
    child_prefix = base.AxisMeasure.child_prefix

    def __init__(self, entries, unit):
        assert all(len(row) == 2 and all(type(v) is int for v in row)
                   and 0 <= row[0] < unit and row[1] > 0 for row in entries)
        self.points = [v for v, _ in entries]
        assert self.points == sorted(set(self.points))
        self.prefix = list(accumulate((w for _, w in entries), initial=0))

    def integral(self, boundary):
        return self.prefix[bisect_left(self.points, boundary)]


def added_widths(measures, packing):
    datum = json.loads(base.geom.BASE.read_text())
    runs = [[box[i] for box in datum["blocks"]] for i in range(3)]
    for e, box in enumerate(packing.large):
        if e not in packing.refined:
            yield tuple(measures[i].mass(box[i]) for i in range(3))
            continue
        order, rev = packing.refined[e]
        columns = []
        for i, k in enumerate(order):
            pref = measures[i].child_prefix(box[i], packing.widths[e][i], packing.pref[k], rev)
            col = [sum(pref[b]-pref[a] for a, b in pieces) for pieces in runs[k]]
            for f in (0, e, len(col)-1):
                assert col[f] == measures[i].mass(packing.place_axis(e, f, i))
            columns.append(col)
        yield from zip(*columns)
    for axis, _, box in packing.markers:
        yield tuple(0 if i == axis else measures[i].mass(box[i]) for i in range(3))


def certified_stream(spec, change):
    totals, old = base.side_widths(spec)
    packing = base.Packing(json.loads((base.SOURCE / "packing-900.json").read_text()))
    background = change["background"]
    assert len(background) == len(change["atoms"]) == 3
    assert all(type(k) is int and k > 0 for k in background)
    measures = [AtomMeasure(items, packing.unit) for items in change["atoms"]]
    new_totals = [totals[i]*(background[i]+m.prefix[-1]) for i, m in enumerate(measures)]

    def leaves():
        for first, extra in zip_longest(old, added_widths(measures, packing)):
            assert first is not None and extra is not None
            yield tuple(background[i]*first[i]+totals[i]*extra[i] for i in range(3))

    return new_totals, leaves()


def check():
    with gzip.open(HERE / "axis-density.json.gz", "rt") as f:
        spec = json.load(f)
    with gzip.open(HERE / "added-masses.json.gz", "rt") as f:
        change = json.load(f)
    check_measures(spec, change)


def check_measures(spec, change):
    """Verify both power sums and the hypotheses for a bound at every grid size."""
    lo, hi = map(Fraction, change["exponent_interval"])
    assert Fraction("1.560") < lo < hi < Fraction("1.561") and hi-lo < Fraction(1,10**8)
    den, leaves = certified_stream(spec, change)
    denom = prod(den)
    low, high = base.PowerTable(denom, lo/3, False), base.PowerTable(denom, hi/3, True)
    table = base.LogTable()
    low_sum = high_sum = count = 0
    histogram = [0]*173
    first_lo, first_hi, second_hi = [0]*3, [0]*3, [0]*3
    for widths in leaves:
        volume = prod(widths)
        assert volume << 13 < denom < volume << 172
        low_q, high_q = low.evaluate(volume), high.evaluate(volume)
        low_sum += low_q
        high_sum += high_q
        count += 1
        k = denom.bit_length()-volume.bit_length()
        k -= (volume << k > denom)
        histogram[k] += high_q
        logs = [table.bounds(a, b) for a, b in zip(widths, den)]
        for i, (a, b) in enumerate(logs):
            first_lo[i] += low_q*a
            first_hi[i] += high_q*b
            j, k = (i+1) % 3, (i+2) % 3
            ylo = 2*a-logs[j][1]-logs[k][1]
            yhi = 2*b-logs[j][0]-logs[k][0]
            second_hi[i] += high_q*max(abs(ylo), abs(yhi))**2
    assert count == 4_755_999 and low_sum > base.SCALE > high_sum
    print("Leaves and root bracket", count, lo, hi, flush=True)
    print("Lower excess and upper deficit in units of 1e-66",
          low_sum-base.SCALE, base.SCALE-high_sum, flush=True)

    # The root is within 1e-8 of both endpoints, with average log contraction < 40.
    # Thus the two endpoint weights bound the root weights after a 1e-6 adjustment.
    eps = Fraction(1, 10**6)
    assert 13*table.log_two[0] > 9*base.LOG_UNIT and 172*table.log_two[1] < 120*base.LOG_UNIT
    low_m = [Fraction(x, base.SCALE*base.LOG_UNIT)*(1-eps) for x in first_lo]
    high_m = [Fraction(x, base.SCALE*base.LOG_UNIT)*(1+eps) for x in first_hi]
    centered_lo = [(2*low_m[i]-high_m[(i+1)%3]-high_m[(i+2)%3])/3 for i in range(3)]
    centered_hi = [(2*high_m[i]-low_m[(i+1)%3]-low_m[(i+2)%3])/3 for i in range(3)]
    variance = [Fraction(x, 9*base.SCALE*base.LOG_UNIT**2)*(1+eps) for x in second_hi]
    overshoot = sum(Fraction(sum(histogram[(3*h*base.LOG_UNIT)//table.log_two[1]:]), base.SCALE)
                    for h in range(9, 40, 3))*(1+eps)
    print("Mean log widths", [(float(a),float(b)) for a,b in zip(low_m,high_m)])
    print("Centered moment and overshoot bounds", list(map(float, variance)), float(overshoot))
    assert 8 < sum(low_m)/3 and sum(high_m)/3 < 9
    assert min(centered_hi) < -Fraction(21,10000) and max(centered_lo) > Fraction(23,10000)
    assert max(max(centered_hi),-min(centered_lo)) < Fraction(26,10000)
    assert max(variance) < Fraction(65,100) and overshoot < Fraction(349,1000)
    print("All-width hypotheses verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact checks.")
    check()
