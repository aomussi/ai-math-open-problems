"""Verify a hierarchical 2-comparable packing and bound its pressure using integers."""

import argparse
from bisect import bisect_left, bisect_right
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import accumulate
import json
from math import prod
from pathlib import Path


HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "rho3-finite-nonattainment-2026-12-03" / "verify_bound.py"
spec = spec_from_file_location("ordered_intervals", PREVIOUS)
geom = module_from_spec(spec)
spec.loader.exec_module(geom)
AXES = (0, 1, 2)
SCALE = geom.standard.SCALE
BASE_HASH = "8ff7e3857300e29be12d22ae8e9e38cf1aac5fbf8bd423d3a6a85db9d3c8093e"


def left_atom(runs, cut):
    return any(lo < cut <= hi for lo, hi in runs)


def ordered(first, second, axes):
    return (all(first[i][-1][1] <= second[i][0][0] for i in axes)
            or all(second[i][-1][1] <= first[i][0][0] for i in axes))


class Packing:
    def __init__(self, certificate):
        data = geom.BASE.read_bytes()
        assert sha256(data).hexdigest() == BASE_HASH == certificate["base_sha256"]
        base = json.loads(data)
        self.volumes, _, self.base_pairs, _ = geom.standard.verified_volumes(base)
        self.D = base["denominator"]
        self.unit = self.D**2
        self.pref = [list(accumulate(row, initial=0)) for row in base["axis_widths"]]
        self.fibers = [[[] for _ in row] for row in base["axis_widths"]]
        self.boxes = []
        for e, block in enumerate(base["blocks"]):
            for i in AXES:
                for a, b in block[i]:
                    for t in range(a, b):
                        self.fibers[i][t].append(e)
            self.boxes.append(tuple(geom.merge((self.pref[i][l], self.pref[i][r])
                                               for l, r in block[i]) for i in AXES))
        self.widths = [tuple(map(geom.length, box)) for box in self.boxes]
        self.large = [tuple(tuple((l*self.D, r*self.D) for l, r in axis) for axis in box)
                      for box in self.boxes]
        self.size = len(self.boxes)
        self.refined = {}
        for i, order, reverse in certificate["refinements"]:
            assert 0 <= i < self.size and i not in self.refined
            assert sorted(order) == list(AXES) and isinstance(reverse, bool)
            self.refined[i] = order, reverse
        self.markers = []
        cuts = set()
        for axis, weight, projection in certificate["markers"]:
            assert axis in AXES and len(projection) == 3 and 0 < weight < self.D
            cut = projection[axis]
            assert type(cut) is int and 0 < cut < self.unit and (axis, cut) not in cuts
            cuts.add((axis, cut))
            for i in AXES:
                if i == axis:
                    continue
                ranges = tuple(tuple(r) for r in projection[i])
                assert ranges and geom.merge(ranges) == ranges
                assert all(type(l) is int and type(r) is int and
                           0 <= l < r <= self.unit for l, r in ranges)
                projection[i] = ranges
            self.markers.append((axis, weight, tuple(projection)))

    def place_axis(self, parent, child, i):
        order, reverse = self.refined[parent]
        axis = self.boxes[child][order[i]]
        if reverse:
            axis = geom.reflect(axis, self.D)
        return geom.place(self.boxes[parent][i], axis, self.D)

    def offset(self, parent, i, cut):
        return sum(max(0, min(r, cut)-l) for l, r in self.large[parent][i])

    def check_children(self, parent, axis, projection):
        """A child meeting the other tag must lie on the required side of the cut."""
        other = [i for i in AXES if i != axis]
        for sep, tag in (other, other[::-1]):
            sign = geom.relation(self.large[parent][sep], projection[sep])[1]
            if sign:
                break
        else:
            raise AssertionError(("no separate axis in exceptional parent", parent))
        cut = projection[axis]
        order, reverse = self.refined[parent]
        threshold = self.offset(parent, axis, cut)
        width = self.widths[parent][axis]
        for child, box in enumerate(self.boxes):
            lo, hi = box[order[axis]][0][0], box[order[axis]][-1][1]
            if reverse:
                lo, hi = self.D-hi, self.D-lo
            if (sign < 0 and hi*width <= threshold) or (sign > 0 and lo*width >= threshold):
                continue
            assert not geom.overlap(self.place_axis(parent, child, tag), projection[tag])
        return self.size

    def donor_children(self, parent, i, cut):
        # The adjacent old atom to the left has a unique relative symbol.
        assert left_atom(self.large[parent][i], cut)
        order, reverse = self.refined[parent]
        axis = order[i]
        width = self.widths[parent][i]
        offset = self.offset(parent, i, cut)
        if reverse:
            idx = bisect_right(self.pref[axis], (width*self.D-offset)//width)-1
        else:
            idx = bisect_left(self.pref[axis], -(-offset//width))-1
        assert 0 <= idx < len(self.fibers[axis])
        return self.fibers[axis][idx]

    def geometry(self):
        additions = defaultdict(lambda: [0, 0, 0])
        exceptional, fine_checks = 0, 0
        for j, (axis, weight, box) in enumerate(self.markers):
            cut = box[axis]
            other = [i for i in AXES if i != axis]
            for k in range(j):
                assert geom.compatible(box, self.markers[k][2]), (j, k)
            idx = bisect_left(self.pref[axis], -(-cut//self.D))-1
            for e, parent in enumerate(self.large):
                if not geom.compatible(parent, box):
                    assert e in self.refined, (j, e)
                    fine_checks += self.check_children(e, axis, box)
                    exceptional += 1
            for e in self.fibers[axis][idx]:
                parent = self.large[e]
                assert left_atom(parent[axis], cut)
                coarse_ok = ordered(parent, box, other)
                if e not in self.refined:
                    if coarse_ok:
                        additions[e, -1][axis] += weight*self.D
                    continue
                for f in self.donor_children(e, axis, cut):
                    assert left_atom(self.place_axis(e, f, axis), cut)
                    if not coarse_ok:
                        sides = {i: self.place_axis(e, f, i) for i in other}
                        if not ordered(sides, box, other):
                            continue
                    additions[e, f][axis] += weight*self.D
        return additions, exceptional, fine_checks

    def old_widths(self, parent, child):
        if child == -1:
            return [w*self.D for w in self.widths[parent]]
        order, _ = self.refined[parent]
        return [self.widths[parent][i]*self.widths[child][order[i]] for i in AXES]

    def pressure(self, additions, exponent, upper):
        theta = exponent/3
        power = geom.standard.power
        divide = geom.standard.ceildiv if upper else lambda n, d: n//d
        opposite_divide = (lambda n, d: n//d) if upper else geom.standard.ceildiv
        base_den = self.D**3
        old = [power(v, base_den, theta, upper) for v in self.volumes]
        opposite = [power(v, base_den, theta, not upper) for v in self.volumes]
        replaced = sum(old[e] for e in self.refined)
        total = sum(v for e, v in enumerate(old) if e not in self.refined)
        total += divide(replaced*sum(old), SCALE)
        den = self.unit**3
        for (e, f), extra in additions.items():
            sides = self.old_widths(e, f)
            grown = prod(w+delta for w, delta in zip(sides, extra))
            assert 0 < grown < den
            old_term = opposite[e] if f < 0 else opposite_divide(opposite[e]*opposite[f], SCALE)
            total += power(grown, den, theta, upper)-old_term
        axis_total = [self.D]*3
        for axis, weight, box in self.markers:
            volume = weight*self.D*prod(geom.length(box[i]) for i in AXES if i != axis)
            assert 0 < volume < den
            total += power(volume, den, theta, upper)
            axis_total[axis] += weight
        assert total > 0
        scale_factor = power(base_den, prod(axis_total), theta, upper)
        return divide(scale_factor*total, SCALE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("lower", type=Fraction)
    parser.add_argument("upper", type=Fraction, nargs="?")
    args = parser.parse_args()
    assert 0 < args.lower < (args.upper or 3) <= 3
    packing = Packing(json.loads(args.certificate.read_text()))
    additions, exceptions, fine = packing.geometry()
    count = packing.size + len(packing.refined)*(packing.size-1) + len(packing.markers)
    print("base pairs", packing.base_pairs, "refined parents", len(packing.refined),
          "markers", len(packing.markers), "total blocks", count, flush=True)
    print("exceptional parent pairs", exceptions, "children checked there", fine,
          "enlarged old blocks", len(additions), flush=True)
    lower = packing.pressure(additions, args.lower, False)
    assert lower > SCALE, (args.lower, lower-SCALE)
    print("lower pressure margin at scale 10^66", lower-SCALE, flush=True)
    if args.upper:
        upper = packing.pressure(additions, args.upper, True)
        assert upper < SCALE, (args.upper, SCALE-upper)
        print("upper pressure margin at scale 10^66", SCALE-upper, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    main()
