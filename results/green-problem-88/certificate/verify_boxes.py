"""Verify the cuboid constructions and bounds in Appendix C using integers."""

from fractions import Fraction
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SCALE = 10**30
BITS = 52

# Box count, numerator over 2**52, grid lower bound, and path-exponent upper bound.
CASES = (
    (43, 2339759678344877, "1.558593", "0.64160430222138"),
    (1882, 2339976375937056, "1.558737", "0.64154488533629"),
)


def read_volumes(path, expected_count):
    data = json.loads(path.read_text(encoding="utf-8"))
    denominator = data["denominator"]
    axes = data["axis_widths"]
    boxes = data["boxes"]
    assert type(denominator) is int and denominator > 0
    assert len(axes) == 3 and len(boxes) == expected_count
    for widths in axes:
        assert all(type(w) is int and w > 0 for w in widths)
        assert sum(widths) == denominator

    volumes = []
    for box in boxes:
        assert len(box) == 3
        lengths = []
        for widths, (left, right) in zip(axes, box):
            assert type(left) is int and type(right) is int
            assert 0 <= left < right <= len(widths)
            lengths.append(sum(widths[left:right]))
        volumes.append(Fraction(prod(lengths), denominator**3))
    assert all(0 < v < 1 for v in volumes) and sum(volumes) < 1

    pairs = 0
    for a, b in combinations(boxes, 2):
        forward = sum(x[1] <= y[0] for x, y in zip(a, b))
        reverse = sum(y[1] <= x[0] for x, y in zip(a, b))
        assert max(forward, reverse) >= 2, (a, b)
        pairs += 1
    return volumes, pairs


def lower_scaled_power(volume, numerator):
    """Return an integer at most SCALE * volume**(numerator / 2**BITS)."""
    root = SCALE * volume.numerator // volume.denominator
    value = SCALE
    for bit in range(BITS - 1, -1, -1):
        root = isqrt(SCALE * root)
        if numerator & (1 << bit):
            value = value * root // SCALE
    return value


def check_ten_boxes():
    volumes, pairs = read_volumes(ROOT / "boxes-10.json", 10)
    numerators = (40, 45, 10, 9, 3)
    lower_bounds = (152626, 162203, 74570, 70619, 40032)
    assert sorted(volumes) == sorted([Fraction(j, 1521) for j in numerators] * 2)
    for j, b in zip(numerators, lower_bounds):
        assert b**60 * 1521**31 <= 10**360 * j**31
    assert 2 * sum(lower_bounds) == 1_000_100 > 10**6
    print(f"10 boxes, {pairs} pairs, volume sum at 31/60 >= 1000100/1000000")

    # The first inequality locates the maximizer u above 3/8. The second
    # shows that F(u)**(-60) > 1 in the symmetric Gowers--Long family.
    assert 3**29 * 8**31 < 5**60
    assert 3**29 * 19**33 > 8**62
    print("Five-box comparison: both integer inequalities verified")


def main():
    if not __debug__:
        raise SystemExit("Use the ordinary Python interpreter with assertions enabled.")
    check_ten_boxes()
    for count, numerator, grid_lower, path_upper in CASES:
        volumes, pairs = read_volumes(ROOT / f"boxes-{count}.json", count)
        lower_sum = sum(lower_scaled_power(v, numerator) for v in volumes)
        assert lower_sum > SCALE
        grid_bound = Fraction(3 * numerator, 2**BITS)
        assert Fraction(grid_lower) < grid_bound
        assert 1 / grid_bound < Fraction(path_upper)
        print(f"{count} boxes, {pairs} pairs, lower sum minus scale = {lower_sum - SCALE}")
        print(f"3*alpha > {grid_lower}, 1/(3*alpha) < {path_upper}")


if __name__ == "__main__":
    main()
