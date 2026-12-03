"""Check enlargements of Cartesian products on an ordered alphabet with inserted symbols."""

from bisect import bisect_left, bisect_right
from collections import defaultdict
from functools import lru_cache
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "rho3-shared-coordinate-2026-12-03"))
import verify_packing as original


class Axis:
    __slots__ = ("runs", "tags", "mask", "lo", "hi", "bins")

    def __init__(self, runs, tags, cuts, coarse):
        self.runs = runs
        self.tags = tuple(tags)
        self.mask = sum(1 << tag for tag in self.tags)
        assert len(set(self.tags)) == len(self.tags)
        tokens = [2*cuts[tag] for tag in self.tags]
        if runs:
            tokens.extend((2*runs[0][0]+1, 2*runs[-1][1]-1))
        self.lo, self.hi = min(tokens), max(tokens)
        self.bins = frozenset(s for l, h in runs
                              for s in range(bisect_right(coarse, l)-1, bisect_left(coarse, h)))

    def disjoint(self, other):
        return (self.hi < other.lo or other.hi < self.lo
                or (not self.mask & other.mask and not original.geom.overlap(self.runs, other.runs)))


def compatible(first, second):
    up = down = 0
    for x, y in zip(first, second):
        up += x.hi < y.lo
        down += y.hi < x.lo
    return (up >= 2 or down >= 2
            or all(x.disjoint(y) for x, y in zip(first, second)))


class Packing:
    def __init__(self):
        self.base = p = original.Packing(json.loads((original.HERE / "packing-900.json").read_text()))
        self.cuts = [box[a] for a, _, box in p.markers]
        self.coarse = [[x*p.D for x in values] for values in p.pref]
        self.old_tags = defaultdict(list)
        for j, (a, _, box) in enumerate(p.markers):
            cut = self.cuts[j]
            other = tuple(i for i in range(3) if i != a)
            slot = bisect_left(self.coarse[a], cut)-1
            incident = set()
            for e in p.fibers[a][slot]:
                whole = original.ordered(p.large[e], box, other)
                if e not in p.refined:
                    if whole:
                        incident.add((e, -1))
                    continue
                for f in p.donor_children(e, a, cut):
                    if whole or original.ordered({i: p.place_axis(e, f, i) for i in other}, box, other):
                        incident.add((e, f))
            for key in incident:
                self.old_tags[key].append(j)
        assert len(self.old_tags) == 146_721

    def axis(self, i, runs, tags):
        return Axis(runs, tags, self.cuts, self.coarse[i])

    @lru_cache(maxsize=None)
    def initial(self, key):
        p = self.base
        e, f = key
        if e == -1:
            a, _, box = p.markers[f]
            return tuple(self.axis(i, () if i == a else box[i], (f,) if i == a else ())
                         for i in range(3))
        assert 0 <= e < p.size
        assert (0 <= f < p.size) if e in p.refined else (f == -1)
        tags = self.old_tags.get(key, ())
        return tuple(self.axis(i, p.place_axis(e, f, i) if f >= 0 else p.large[e][i],
                               [j for j in tags if p.markers[j][0] == i])
                     for i in range(3))

    def add(self, box, j):
        a = self.base.markers[j][0]
        axis = box[a]
        assert not axis.mask & (1 << j)
        new = list(box)
        new[a] = self.axis(a, axis.runs, (*axis.tags, j))
        return tuple(new)

    def add_run(self, box, a, l, h):
        assert 0 <= a < 3 and 0 <= l < h <= self.base.unit
        old = box[a]
        extra = ((l, h),)
        assert not original.geom.overlap(old.runs, extra)
        new = list(box)
        new[a] = self.axis(a, original.geom.merge((*old.runs, *extra)), old.tags)
        return tuple(new)

    def marker_additions(self):
        """Each extra atom maps to the adjacent regular symbol on its left."""
        marks = self.base.markers
        additions = []
        for j, (a, _, source) in enumerate(marks):
            other = tuple(i for i in range(3) if i != a)
            for f, (b, _, target) in enumerate(marks):
                if b == a or not original.left_atom(target[a], self.cuts[j]):
                    continue
                signs = [original.geom.relation(target[i], source[i])[1] for i in other]
                if signs[0] and signs[0] == signs[1]:
                    additions.append((j, -1, f))
        return additions

    def configured(self, certificate):
        additions = [tuple(row) for row in certificate["additions"]]
        assert len(set(additions)) == len(additions)
        fixed = self.marker_additions()
        assert len(fixed) == 712
        boxes = {(-1, j): self.initial((-1, j)) for j in range(len(self.cuts))}
        for j, e, f in fixed + additions:
            assert 0 <= j < len(self.cuts)
            if e >= 0:
                assert e < self.base.size
            else:
                assert (j, e, f) in fixed
            key = e, f
            boxes[key] = self.add(boxes.get(key) or self.initial(key), j)
        for a, l, h, e, f in certificate["interval_additions"]:
            assert 0 <= e < self.base.size
            key = e, f
            boxes[key] = self.add_run(boxes.get(key) or self.initial(key), a, l, h)
        return boxes


class Index:
    """A shared regular coordinate lies in a shared coarse bin; inserted coordinates are distinct."""

    def __init__(self):
        self.bins = [defaultdict(set) for _ in range(3)]
        self.tags = defaultdict(set)

    def record(self, key, box):
        for i, axis in enumerate(box):
            for s in axis.bins:
                self.bins[i][s].add(key)
            for j in axis.tags:
                self.tags[j].add(key)

    def neighbors(self, box):
        found = set()
        for i, axis in enumerate(box):
            for s in axis.bins:
                found.update(self.bins[i].get(s, ()))
            for j in axis.tags:
                found.update(self.tags.get(j, ()))
        return found

