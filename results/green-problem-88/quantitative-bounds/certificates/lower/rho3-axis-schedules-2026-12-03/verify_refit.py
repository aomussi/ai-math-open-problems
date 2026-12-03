"""Apply integer density multipliers to a certified Cartesian packing."""

from bisect import bisect_right
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "rho3-coordinate-types-2026-12-03"
sys.path.insert(0, str(SOURCE))
import verify_atoms as previous


def read_gzip(path):
    with gzip.open(path, "rt") as stream:
        return json.load(stream)


def refitted_measures(fit):
    spec = read_gzip(SOURCE / "axis-density.json.gz")
    change = read_gzip(SOURCE / "added-masses.json.gz")
    geometry = json.loads((previous.base.SOURCE / "packing-900.json").read_text())
    packing = previous.base.Packing(geometry)
    subdivisions = fit["subdivisions"]
    old_subdivisions = spec["subdivisions"]
    assert type(subdivisions) is int and 0 < subdivisions <= old_subdivisions
    assert old_subdivisions % subdivisions == 0
    stride = old_subdivisions // subdivisions
    assert len(fit["multipliers"]) == 3
    for axis, multipliers in enumerate(fit["multipliers"]):
        markers = [j for j, (a, _, _) in enumerate(packing.markers) if a == axis]
        physical = subdivisions * (len(packing.pref[axis]) - 1)
        assert len(multipliers) == physical + len(markers)
        assert all(type(k) is int and k > 0 for k in multipliers)
        old_density = spec["density"][axis]
        measure = previous.base.AxisMeasure(
            packing.pref[axis], packing.D, old_subdivisions, old_density)
        cuts = measure.ends[::stride]
        assert len(cuts) == physical + 1 and cuts[-1] == packing.unit
        factors = spec["marker_factors"]
        old_total = measure.sums[-1] + sum(
            packing.markers[j][1] * packing.D * factors[j] for j in markers)
        new_total = 0
        for j, k in enumerate(multipliers[:physical]):
            new_total += k * (measure.sums[(j+1)*stride] - measure.sums[j*stride])
        for j, k in zip(markers, multipliers[physical:]):
            factors[j] *= k
            new_total += packing.markers[j][1] * packing.D * factors[j]
        spec["density"][axis] = [d * multipliers[j//stride]
                                 for j, d in enumerate(old_density)]
        # Keep the old mix of discrete and physical mass before normalizing the axis.
        change["background"][axis] *= new_total
        change["atoms"][axis] = [
            (x, w * old_total * multipliers[bisect_right(cuts, x)-1])
            for x, w in change["atoms"][axis]]
    change["exponent_interval"] = fit["exponent_interval"]
    return spec, change


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the integer checks.")
    previous.check_measures(*refitted_measures(read_gzip(HERE / "multipliers.json.gz")))
