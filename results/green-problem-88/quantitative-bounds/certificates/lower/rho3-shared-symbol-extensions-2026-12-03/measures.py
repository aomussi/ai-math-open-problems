"""Exact masses for the physical intervals and the 900 previously inserted symbols."""

from itertools import accumulate
from math import prod
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "rho3-axis-schedules-2026-12-03"))
import verify_refit as refit


class Measures:
    def __init__(self, geometry):
        p = geometry.base
        fit = refit.read_gzip(ROOT / "rho3-interval-contact-2026-12-03" / "multipliers-256.json.gz")
        self.spec, self.change = refit.refitted_measures(fit)
        self.axis = []
        self.total = []
        self.special = [0]*len(p.markers)
        for i in range(3):
            continuous = refit.previous.base.AxisMeasure(
                p.pref[i], p.D, self.spec["subdivisions"], self.spec["density"][i])
            discrete = refit.previous.AtomMeasure(self.change["atoms"][i], p.unit)
            background = self.change["background"][i]
            tags = [j for j, (a, _, _) in enumerate(p.markers) if i == a]
            weights = [p.D*p.markers[j][1]*self.spec["marker_factors"][j] for j in tags]
            old_total = continuous.sums[-1]+sum(weights)
            for j, w in zip(tags, weights):
                self.special[j] = background*w
            self.total.append(old_total*(background+discrete.prefix[-1]))
            self.axis.append((continuous, discrete, background, old_total))
        self.volume_denominator = prod(self.total)

    def widths(self, box):
        result = []
        for i, side in enumerate(box):
            cont, atoms, back, old_total = self.axis[i]
            mass = back*cont.mass(side.runs)+old_total*atoms.mass(side.runs)
            result.append(mass+sum(self.special[j] for j in side.tags))
        return tuple(result)


def augmented_stream(geometry, boxes, certificate):
    """Recompute every side affected by a special mass or by an enlargement."""
    p = geometry.base
    measures = Measures(geometry)
    scale = certificate["weight_denominator"]
    factors = certificate["weight_numerators"]
    assert type(scale) is int and scale > 0 and len(factors) == len(p.markers)
    assert all(type(k) is int and k > 0 for k in factors)
    deltas = [(k-scale)*w for k, w in zip(factors, measures.special)]
    denominators = [scale*d for d in measures.total]
    for (a, _, _), delta in zip(p.markers, deltas):
        denominators[a] += delta
    sizes = [p.size if e in p.refined else 1 for e in range(p.size)]
    starts = list(accumulate(sizes, initial=0))
    overrides = {}
    for key in set(geometry.old_tags) | set(boxes):
        e, f = key
        index = starts[-1]+f if e < 0 else starts[e]+max(f, 0)
        old_box = geometry.initial(key)
        final = boxes.get(key, old_box)
        old_widths = measures.widths(old_box)
        grown = measures.widths(final) if key in boxes else old_widths
        widths = tuple(scale*v+sum(deltas[j] for j in side.tags) for v, side in zip(grown, final))
        assert index not in overrides
        overrides[index] = (old_widths, widths)
    # The inherited iterator also verifies the original geometry, including all
    # the donors. Compare its sides exactly with the direct sums on every override.
    old_den, old_leaves = refit.previous.certified_stream(measures.spec, measures.change)
    assert old_den == measures.total

    def leaves():
        for index, sides in enumerate(old_leaves):
            if index in overrides:
                expected, widths = overrides.pop(index)
                assert expected == sides
                yield widths
            else:
                yield tuple(scale*v for v in sides)
        assert not overrides

    return denominators, leaves()
