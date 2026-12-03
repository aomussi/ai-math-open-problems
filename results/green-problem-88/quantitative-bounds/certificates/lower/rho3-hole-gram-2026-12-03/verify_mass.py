"""Recompute every box width after adding physical coordinate masses."""

import gzip
from importlib.util import module_from_spec, spec_from_file_location
from itertools import accumulate, zip_longest
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "rho3-shared-symbol-extensions-2026-12-03"
sys.path.insert(0, str(PREVIOUS))
from geometry import Packing
from measures import augmented_stream, refit


def new_widths(geometry, old_certificate, extra):
    packing = geometry.base
    scale = extra["denominator"]
    assert type(scale) is int and scale > 0
    measures = []
    assert len(extra["axes"]) == 3
    for entries in extra["axes"]:
        measures.append(refit.previous.AtomMeasure(entries, packing.unit))
    boxes = geometry.configured(old_certificate)
    old_den, old_widths = augmented_stream(geometry, boxes, old_certificate)
    new_den = [d*(scale+m.prefix[-1]) for d, m in zip(old_den, measures)]
    sizes = [packing.size if e in packing.refined else 1 for e in range(packing.size)]
    offsets = list(accumulate(sizes, initial=0))
    extras = {}
    for axis, lo, hi, parent, child in old_certificate["interval_additions"]:
        index = offsets[parent] + max(0, child)
        extras.setdefault(index, [0, 0, 0])[axis] += measures[axis].mass(((lo, hi),))

    def widths():
        physical = refit.previous.added_widths(measures, packing)
        for index, (old, added) in enumerate(zip_longest(old_widths, physical)):
            assert old is not None and added is not None
            if index in extras:
                added = tuple(x+y for x, y in zip(added, extras.pop(index)))
            yield tuple(scale*x+d*y for x, d, y in zip(old, old_den, added))
        assert not extras

    return new_den, widths()


def main():
    with gzip.open(HERE / "masses.json.gz", "rt") as stream:
        extra = json.load(stream)
    old = refit.read_gzip(PREVIOUS / "certificate.json.gz")
    geometry = Packing()
    spec = spec_from_file_location("previous_box_certificate", PREVIOUS / "verify.py")
    verification = module_from_spec(spec)
    spec.loader.exec_module(verification)
    boxes = geometry.configured(old)
    first, second = verification.verify_boxes(geometry, boxes)
    print(f"Verified {len(boxes)} changed boxes with {first} and {second} comparisons.",
          flush=True)
    den, widths = new_widths(geometry, old, extra)
    verification.verify_pressure(den, widths, extra["exponent_interval"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the certificate checks.")
    main()
