"""Certify the leaf pressure and the three logarithmic moments by integer bounds."""

from collections import defaultdict
from fractions import Fraction
import gzip
import json
from math import prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "rho3-shared-coordinate-2026-12-03"
sys.path.insert(0, str(SOURCE))
from verify_density import AXES, AxisMeasure, Packing, PowerTable, SCALE, geom

LOG_UNIT = 10**10


def side_widths(spec):
    original = json.loads((SOURCE / "packing-900.json").read_text())
    packing = Packing(original)
    factors = spec["marker_factors"]
    assert len(factors) == len(packing.markers)
    assert all(type(k) is int and k > 0 for k in factors)
    # Each marker keeps its position and its incidence. Use its new mass in the
    # original geometry check so sums of several incident markers are exact.
    packing.markers = [(a, wt*k, box) for (a, wt, box), k in zip(packing.markers, factors)]
    changes, _, _ = packing.geometry()
    refined_additions = defaultdict(list)
    for (e, f), additions in changes.items():
        if f >= 0:
            refined_additions[e].append((f, additions))
    measures = [AxisMeasure(packing.pref[i], packing.D, spec["subdivisions"], spec["density"][i])
                for i in AXES]
    totals = [measure.sums[-1] for measure in measures]
    for a, wt, _ in packing.markers:
        totals[a] += wt*packing.D
    base = json.loads(geom.BASE.read_text())["blocks"]
    runs = [[block[i] for block in base] for i in AXES]

    def generate():
        for e, box in enumerate(packing.large):
            if e not in packing.refined:
                extra = changes.get((e, -1), (0, 0, 0))
                yield tuple(measures[i].mass(box[i])+extra[i] for i in AXES)
                continue
            order, rev = packing.refined[e]
            widths = []
            for i, k in enumerate(order):
                prefix = measures[i].child_prefix(box[i], packing.widths[e][i], packing.pref[k], rev)
                column = [sum(prefix[b]-prefix[a] for a, b in intervals) for intervals in runs[k]]
                for f in (0, e, len(column)-1):
                    assert column[f] == measures[i].mass(packing.place_axis(e, f, i))
                widths.append(column)
            for f, extra in refined_additions[e]:
                for i in AXES:
                    widths[i][f] += extra[i]
            yield from zip(*widths)
        for axis, wt, box in packing.markers:
            yield tuple(wt*packing.D if i == axis else measures[i].mass(box[i]) for i in AXES)

    return totals, generate()


def log_ratio(a, b):
    """Bounds on log(b/a) in LOG_UNIT units, with b/2 <= a <= b."""
    assert b <= 2*a and a <= b
    z = Fraction(b-a, b+a)
    square = z*z
    term = z
    partial = 0
    for k in range(12):
        partial += 2*term/(2*k+1)
        term *= square
    tail = 2*term/(25*(1-square))
    lo = partial*LOG_UNIT
    hi = (partial+tail)*LOG_UNIT
    return lo.numerator//lo.denominator, -(-hi.numerator//hi.denominator)


class LogTable:
    def __init__(self, bins=1 << 14):
        self.bins = bins
        self.values = [None]*(bins//2) + [log_ratio(j, bins) for j in range(bins//2, bins+1)]
        self.log_two = self.values[bins//2]

    def bounds(self, num, den):
        assert 0 < num <= den
        shift = den.bit_length()-num.bit_length()
        if num << shift > den:
            shift -= 1
        key = ((num << shift)*self.bins)//den
        lo = self.values[min(key+1, self.bins)][0]
        hi = self.values[key][1]
        return shift*self.log_two[0]+lo, shift*self.log_two[1]+hi


def main(file):
    with gzip.open(file, "rt") as stream:
        spec = json.load(stream)
    lower, upper = map(Fraction, spec["exponent_interval"])
    assert 0 < upper-lower < Fraction(1, 10**8) and Fraction("1.56") < lower < upper < Fraction("1.561")
    den, leaves = side_widths(spec)
    volume_den = prod(den)
    low = PowerTable(volume_den, lower/3, False)
    high = PowerTable(volume_den, upper/3, True)
    ltab = LogTable()
    lower_sum = upper_sum = count = 0
    by_volume = [0]*173
    first_lo = [0]*3
    first_hi = [0]*3
    second_hi = [0]*3
    for sides in leaves:
        volume = prod(sides)
        assert volume << 172 > volume_den and volume << 13 < volume_den
        # 3 < s=-log(v)/3 < 40. At the root, the true probability lies
        # between (1-1e-6) times the lower entry and (1+1e-6) times the upper.
        left = low.evaluate(volume)
        right = high.evaluate(volume)
        bin_index = volume_den.bit_length()-volume.bit_length()
        if volume << bin_index > volume_den:
            bin_index -= 1
        by_volume[bin_index] += right
        lower_sum += left
        upper_sum += right
        count += 1
        intervals = [ltab.bounds(a, b) for a, b in zip(sides, den)]
        for i, (a, b) in enumerate(intervals):
            first_lo[i] += left*a
            first_hi[i] += right*b
            others = [intervals[(i+1)%3], intervals[(i+2)%3]]
            yl = 2*a - sum(v for _, v in others)
            yu = 2*b - sum(v for v, _ in others)
            second_hi[i] += right*max(abs(yl), abs(yu))**2
    assert count == 4_755_999 and lower_sum > SCALE > upper_sum
    # log(2) is also certified above. For 0<t<4e-7, 1-t <= exp(-t),
    # exp(t) <= 1/(1-t) < 1+1e-6.
    assert 13*ltab.log_two[0] > 9*LOG_UNIT and 172*ltab.log_two[1] < 120*LOG_UNIT
    eps = Fraction(1, 10**6)
    lo = [Fraction(v, SCALE*LOG_UNIT)*(1-eps) for v in first_lo]
    hi = [Fraction(v, SCALE*LOG_UNIT)*(1+eps) for v in first_hi]
    var = [Fraction(v, 9*SCALE*LOG_UNIT**2)*(1+eps) for v in second_hi]
    print("Leaf count", count, "root bracket", lower, upper)
    print("Lower pressure excess, upper deficit (units 1e-66)", lower_sum-SCALE, SCALE-upper_sum)
    print("Mean log width intervals", [(float(a),float(b)) for a,b in zip(lo,hi)])
    print("Centered second moments bounded above by", list(map(float,var)))
    assert lo[1]-hi[2] > Fraction(4, 1000)
    assert max(hi)-min(lo) < Fraction(6, 1000)
    centered_lo = [(2*lo[i]-hi[(i+1)%3]-hi[(i+2)%3])/3 for i in AXES]
    centered_hi = [(2*hi[i]-lo[(i+1)%3]-lo[(i+2)%3])/3 for i in AXES]
    assert max(var) < Fraction(65,100) and max(centered_lo) > Fraction(23,10000)
    assert min(centered_hi) < -Fraction(21,10000)
    assert max(max(centered_hi),-min(centered_lo)) < Fraction(26,10000)
    assert 8 < sum(lo)/3 and sum(hi)/3 < 9
    def overshoot(threshold):
        # For s>h, -log_2(v)>3h/log(2). Floor its certified lower bound.
        bound = Fraction(0)
        for h in range(threshold, 40, 3):
            k = (3*h*LOG_UNIT)//ltab.log_two[1]
            bound += Fraction(sum(by_volume[k:]), SCALE)*(1+eps)
        return bound
    print("Overshoot probability bounds", {h:float(overshoot(h)) for h in range(7,14)})
    assert overshoot(9) < Fraction(349,1000)
    print("Certified centered means, variances and overshoot.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact checks.")
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "axis-density.json.gz")
