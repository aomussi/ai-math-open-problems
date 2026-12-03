"""Verify the extra singleton boxes, the donated symbols and the critical exponent."""
from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import accumulate, combinations
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "rho3-hole-gram-2026-12-03"))
from verify_mass import Packing, PREVIOUS, new_widths, refit
from measures import Measures


def separated(point, box, axes):
    return (all(point[a] < box[a].lo for a in axes)
            or all(point[a] > box[a].hi for a in axes))


def verify_geometry(geometry, modified, rows):
    p = geometry.base
    old_count = sum(p.size if e in p.refined else 1 for e in range(p.size)) + len(p.markers)
    assert old_count == 4_755_999
    offsets = list(accumulate((p.size if e in p.refined else 1 for e in range(p.size)), initial=0))
    incident = defaultdict(set)
    for key, tags in geometry.old_tags.items():
        for tag in tags:
            incident[tag].add(key)
    for key, box in modified.items():
        for side in box:
            for tag in side.tags:
                incident[tag].add(key)

    @lru_cache(maxsize=None)
    def box_for(key):
        return modified.get(key) or geometry.initial(key)

    points = []
    added = defaultdict(lambda: [0, 0, 0])
    incident_tests = donor_tests = 0
    for k, s, t, cell, mass, donors in rows:
        assert all(type(v) is int for v in (k, s, t, cell, mass))
        assert 0 <= k < 3 and 0 <= s < len(p.markers) and 0 <= t < len(p.markers)
        i, j = (k+1) % 3, (k+2) % 3
        assert (p.markers[s][0], p.markers[t][0]) == (i, j)
        assert 0 <= cell < p.unit and mass > 0
        # Collapse a fresh letter to this ordinary cell. Old markers are even.
        point = [0, 0, 0]
        point[k], point[i], point[j] = 2*cell+1, 2*geometry.cuts[s], 2*geometry.cuts[t]
        for key in incident[s]:
            assert separated(point, box_for(key), (j, k)), (key, s, t)
        for key in incident[t]:
            assert separated(point, box_for(key), (i, k)), (key, s, t)
        incident_tests += len(incident[s])+len(incident[t])
        assert len(donors) == len(set(donors))
        for idx in donors:
            assert type(idx) is int and 0 <= idx < old_count
            if idx >= offsets[-1]:
                key = -1, idx-offsets[-1]
            else:
                parent = bisect_right(offsets, idx)-1
                key = parent, idx-offsets[parent] if parent in p.refined else -1
            box = box_for(key)
            assert any(l <= cell < h for l, h in box[k].runs)
            assert separated(point, box, (i, j)), (key, s, t, cell)
            added[idx][k] += mass
        points.append(point)
        donor_tests += len(donors)
    for a, b in combinations(points, 2):
        assert max(sum(i < j for i, j in zip(a, b)), sum(i > j for i, j in zip(a, b))) >= 2
    print("New boxes, old marker comparisons, donor incidences, new pairs",
          len(rows), incident_tests, donor_tests, len(rows)*(len(rows)-1)//2, flush=True)
    return old_count, added


def verify():
    old = refit.read_gzip(PREVIOUS / "certificate.json.gz")
    extra = refit.read_gzip(ROOT / "rho3-path-correlation-2026-12-03" / "masses.json.gz")
    cert = refit.read_gzip(HERE / "certificate.json.gz")
    spec = spec_from_file_location("old_packing_verifier", PREVIOUS / "verify.py")
    previous = module_from_spec(spec)
    spec.loader.exec_module(previous)
    geometry = Packing()
    modified = geometry.configured(old)
    print("Previous comparisons", previous.verify_boxes(geometry, modified), flush=True)
    rows = cert["boxes"]
    old_count, added = verify_geometry(geometry, modified, rows)
    scale = cert["denominator"]
    assert type(scale) is int and scale > 0 and len(rows) == 392
    measure = Measures(geometry)
    # Convert each old marker into the integer units used by new_widths.
    marker_mass = [w * f * extra["denominator"]
                   for w, f in zip(measure.special, old["weight_numerators"])]
    den, old_stream = new_widths(geometry, old, extra)
    totals = [scale]*3
    for k, _, _, _, mass, _ in rows:
        totals[k] += mass

    def enlarged_stream():
        count = 0
        for idx, widths in enumerate(old_stream):
            count += 1
            delta = added.pop(idx, (0, 0, 0))
            yield tuple(scale*x+n*d for x, n, d in zip(widths, den, delta))
        assert count == old_count and not added
        for k, s, t, _, mass, _ in rows:
            widths = [0]*3
            widths[k] = den[k]*mass
            widths[(k+1) % 3] = scale*marker_mass[s]
            widths[(k+2) % 3] = scale*marker_mass[t]
            yield tuple(widths)

    new_den = [w*t for w, t in zip(den, totals)]
    previous.verify_pressure(new_den, enlarged_stream(), cert["exponent_interval"],
                             expected_count=old_count+len(rows))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
