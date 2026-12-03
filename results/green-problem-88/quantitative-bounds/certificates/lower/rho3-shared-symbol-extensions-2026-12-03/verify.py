"""Check the complete packing, its pressure root and the all-width moment bounds."""

from fractions import Fraction
from math import prod

from crosscheck import verify as verify_boxes
from geometry import HERE, Packing
from measures import augmented_stream, refit
from renewal import BINS, MASS, all_width_constant, renewal_bound


def verify_pressure(den, leaves, bracket, *, expected_count=4_755_999):
    lo, hi = map(Fraction, bracket)
    assert Fraction("1.560") < lo < hi < Fraction("1.561") and hi-lo < Fraction(1, 10**8)
    base = refit.previous.base
    denominator = prod(den)
    lower = base.PowerTable(denominator, lo/3, False)
    upper = base.PowerTable(denominator, hi/3, True)
    logs = base.LogTable()
    scale, unit = base.SCALE, base.LOG_UNIT
    low_sum = high_sum = count = 0
    first_low, first_high, second_high = [0]*3, [0]*3, [0]*3
    histogram = [0]*173
    step_mass = [0]*(40*BINS)
    for widths in leaves:
        v = prod(widths)
        assert v << 13 < denominator < v << 172
        low, high = lower.evaluate(v), upper.evaluate(v)
        low_sum += low
        high_sum += high
        count += 1
        k = denominator.bit_length()-v.bit_length()
        k -= v << k > denominator
        histogram[k] += high
        bounds = [logs.bounds(w, n) for w, n in zip(widths, den)]
        total_low = sum(l for l, _ in bounds)
        total_high = sum(h for _, h in bounds)
        assert 16*total_low > 3*27*unit and total_high < 3*31*unit
        j = total_low*BINS//(3*unit)
        assert BINS*total_high <= (j+2)*3*unit
        step_mass[j] += low
        for i, (l, h) in enumerate(bounds):
            j, k = (i+1) % 3, (i+2) % 3
            first_low[i] += low*l
            first_high[i] += high*h
            ylo = 2*l-bounds[j][1]-bounds[k][1]
            yhi = 2*h-bounds[j][0]-bounds[k][0]
            second_high[i] += high*max(abs(ylo), abs(yhi))**2
    print("Labels and root bracket", count, lo, hi, flush=True)
    print("Lower excess and upper deficit in units of 1e-66", low_sum-scale, scale-high_sum, flush=True)
    assert count == expected_count and low_sum > scale > high_sum
    assert 13*logs.log_two[0] > 9*unit and 172*logs.log_two[1] < 120*unit
    eps = Fraction(1, 10**6)
    mean_low = [Fraction(x, scale*unit)*(1-eps) for x in first_low]
    mean_high = [Fraction(x, scale*unit)*(1+eps) for x in first_high]
    centered_low = [(2*mean_low[i]-mean_high[(i+1)%3]-mean_high[(i+2)%3])/3 for i in range(3)]
    centered_high = [(2*mean_high[i]-mean_low[(i+1)%3]-mean_low[(i+2)%3])/3 for i in range(3)]
    second = [Fraction(x, 9*scale*unit**2)*(1+eps) for x in second_high]
    excess = sum(Fraction(sum(histogram[(3*h*unit)//logs.log_two[1]:]), scale)
                 for h in range(9, 40, 3))*(1+eps)
    print("Mean log widths", [(float(l), float(h)) for l, h in zip(mean_low, mean_high)])
    print("Centered mean intervals", [(float(l), float(h)) for l, h in zip(centered_low, centered_high)])
    print("Centered second moments and overshoot bounds", list(map(float, second)), float(excess), flush=True)
    assert Fraction("8.13") < sum(mean_low)/3 and sum(mean_high)/3 < Fraction("8.15")
    assert min(centered_high) < -Fraction(2129, 10**6) and max(centered_low) > Fraction(2335, 10**6)
    assert max(max(centered_high), -min(centered_low)) < Fraction(26, 10000)
    assert max(second) < Fraction(649, 1000) and excess < Fraction(349, 1000)
    cells = [q*(10**6-1)*MASS//(10**6*scale) for q in step_mass]
    renewal = renewal_bound(cells)
    print("Uniform conditional renewal probability bound", renewal, float(renewal), flush=True)
    all_width_constant(renewal)
    return lo, hi, Fraction(low_sum-scale, scale), Fraction(scale-high_sum, scale)


def main():
    certificate = refit.read_gzip(HERE / "certificate.json.gz")
    geometry = Packing()
    boxes = geometry.configured(certificate)
    ordinary, changed = verify_boxes(geometry, boxes)
    print("Boxes checked against the whole packing", len(boxes), flush=True)
    print("Explicit comparisons after the two reductions", ordinary, changed, flush=True)
    den, leaves = augmented_stream(geometry, boxes, certificate)
    verify_pressure(den, leaves, certificate["exponent_interval"])
    print("All-width hypotheses verified.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact checks.")
    main()
