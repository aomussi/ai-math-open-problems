"""Cover every pair with a modified box, using exact interval comparisons."""

from bisect import bisect_left, bisect_right

from geometry import Index, compatible, original


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


class TemplateAxis:
    def __init__(self, packing, axis):
        self.knots = packing.pref[axis]
        fibers = packing.fibers[axis]
        n = len(fibers)
        size = self.size = 1 << (n-1).bit_length()
        self.tree = [0]*(2*size)
        for j, fiber in enumerate(fibers):
            self.tree[size+j] = sum(1 << e for e in fiber)
        for j in reversed(range(1, size)):
            self.tree[j] = self.tree[2*j] | self.tree[2*j+1]
        self.starts_after = [0]*(n+1)
        self.ends_before = [0]*(n+1)
        for e, box in enumerate(packing.boxes):
            self.starts_after[bisect_left(self.knots, box[axis][0][0])] |= 1 << e
            self.ends_before[bisect_left(self.knots, box[axis][-1][1])] |= 1 << e
        for j in reversed(range(n)):
            self.starts_after[j] |= self.starts_after[j+1]
        for j in range(1, n+1):
            self.ends_before[j] |= self.ends_before[j-1]

    def hit(self, lo, hi):
        left, right = self.size+lo, self.size+hi
        out = 0
        while left < right:
            if left & 1:
                out |= self.tree[left]
                left += 1
            if right & 1:
                right -= 1
                out |= self.tree[right]
            left //= 2
            right //= 2
        return out

    def relations(self, runs, low, high, width, reverse):
        """Boxes intersecting, entirely left of, or entirely right of this side."""
        if reverse:
            extent = self.knots[-1]*width
            low, high = extent-high, extent-low
            runs = [(extent-h, extent-l) for l, h in runs]
        hit = 0
        for l, h in runs:
            if l < h:
                first = bisect_right(self.knots, l//width)-1
                last = bisect_left(self.knots, -(-h//width))
                hit |= self.hit(first, last)
        left = self.ends_before[bisect_right(self.knots, low//width)-1]
        right = self.starts_after[bisect_left(self.knots, -(-high//width))]
        return (hit, right, left) if reverse else (hit, left, right)


def candidates(relations):
    (ha, la, ra), (hb, lb, rb), (hc, lc, rc) = relations
    concordant = (la & lb) | (lb & lc) | (lc & la) | (ra & rb) | (rb & rc) | (rc & ra)
    return (ha | hb | hc) & ~concordant


class OrdinaryComparison:
    """The monotone collapse sends all old donated symbols to the preceding cell."""

    def __init__(self, geometry):
        self.geom = geometry
        self.axes = [TemplateAxis(geometry.base, i) for i in range(3)]

    def exceptional(self, box):
        geometry, axes = self.geom, self.axes
        p = geometry.base
        physical = [original.geom.merge((*side.runs,
                        *((geometry.cuts[j]-1, geometry.cuts[j]) for j in side.tags)))
                    for side in box]
        parents = candidates([axis.relations(runs, runs[0][0], runs[-1][1], p.D, False)
                              for axis, runs in zip(axes, physical)])
        for e in members(parents):
            if e not in p.refined:
                yield e, -1
                continue
            order, reverse = p.refined[e]
            relations = []
            for i, runs in enumerate(physical):
                compressed = [(p.offset(e, i, l), p.offset(e, i, h)) for l, h in runs]
                relations.append(axes[order[i]].relations(
                    compressed, compressed[0][0], compressed[-1][1], p.widths[e][i], reverse))
            for f in members(candidates(relations)):
                yield e, f


def verify(geometry, boxes):
    comparison = OrdinaryComparison(geometry)
    index = Index()
    for key, box in boxes.items():
        index.record(key, box)
    ordinary_tests = modified_tests = 0
    for key, box in boxes.items():
        for other in comparison.exceptional(box):
            if other not in boxes:
                assert compatible(box, geometry.initial(other)), (key, other)
                ordinary_tests += 1
        for other in index.neighbors(box):
            if other < key:
                assert compatible(box, boxes[other]), (key, other)
                modified_tests += 1
    return ordinary_tests, modified_tests
