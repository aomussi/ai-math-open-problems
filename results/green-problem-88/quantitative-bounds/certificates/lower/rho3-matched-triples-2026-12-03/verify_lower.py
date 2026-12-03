"""Verify simultaneous mass changes on disjoint intervals of the ordered packing."""
from bisect import bisect_left
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from itertools import accumulate
from pathlib import Path


HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "rho3-projection-energy-2026-12-03"
spec = spec_from_file_location("projection_packing", PREVIOUS / "verify_lower.py")
previous = module_from_spec(spec)
spec.loader.exec_module(previous)
packing = previous.packing
base = packing.widened.base
read = base.prior.refit.read_gzip


def check_endpoints(p, axis, starts, stops, sides, original):
    """No ordinary side is allowed to acquire or lose a member inside a changed interval."""
    def boundary(t):
        j = bisect_left(starts, t) - 1
        assert j < 0 or stops[j] <= t, (axis, starts[j], t, stops[j])

    for e, box in enumerate(p.large):
        pieces = box[axis]
        for lo, hi in pieces:
            boundary(lo)
            boundary(hi)
        if e not in p.refined:
            continue
        order, reverse = p.refined[e]
        measure = p.widths[e][axis]
        ends = list(accumulate(hi-lo for lo, hi in pieces))
        assert ends[-1] == p.D * measure
        for cut in p.pref[order[axis]][1:-1]:
            offset = measure * (p.D-cut if reverse else cut)
            j = bisect_left(ends, offset)
            boundary(pieces[j][1] - (ends[j]-offset))
    for marked_axis, _, box in p.markers:
        if axis != marked_axis:
            for lo, hi in box[axis]:
                boundary(lo)
                boundary(hi)
    for i, lo, hi, _, _ in original["interval_additions"]:
        if i == axis:
            boundary(lo)
            boundary(hi)
    for box in sides:
        for kind, *args in box[axis]:
            if kind == "run":
                for t in args:
                    boundary(t)


def reweight_intervals(rows, sides, weights, scale, denominators, incident, key_of, side_mass,
                       additions, totals, widths, *, certificate=HERE / "lower.json.gz",
                       previous_cert=PREVIOUS / "lower.json.gz"):
    totals, widths, _ = packing.reweight(rows, sides, weights, scale, denominators, incident,
                                         key_of, side_mass, additions, totals, widths,
                                         certificate=previous_cert)
    p = base.prior.Packing().base
    original = read(base.prior.PREVIOUS / "certificate.json.gz")
    offsets = list(accumulate((p.size if e in p.refined else 1 for e in range(p.size)), initial=0))
    cert = read(certificate)
    assert cert["denominator"] == scale
    moves = [[] for _ in range(3)]
    for i, lo, hi, amount in cert["intervals"]:
        assert all(type(v) is int for v in (i, lo, hi, amount))
        assert i in range(3) and 0 <= lo < hi <= p.unit and amount
        moves[i].append((lo, hi, amount))
    old_atoms = read(previous_cert)["atoms"]
    incidences = 0
    for i, changes in enumerate(moves):
        changes.sort()
        starts = [lo for lo, _, _ in changes]
        stops = [hi for _, hi, _ in changes]
        assert all(hi <= lo for hi, lo in zip(stops, starts[1:]))
        check_endpoints(p, i, starts, stops, sides, original)
        old = sorted((t, amt) for j, kind, t, amt in old_atoms if j == i and kind == "run")
        old_t = [t for t, _ in old]
        old_sum = list(accumulate((amt for _, amt in old), initial=0))
        for j, (lo, hi, amount) in enumerate(changes):
            # Every ordinary cell in this interval is rescaled by the same positive factor.
            # Marker and fresh symbols have their own measures, even at an interior cut.
            before = scale * side_mass(i, ("run", lo, hi))
            before += denominators[i] * (old_sum[bisect_left(old_t, hi)] -
                                         old_sum[bisect_left(old_t, lo)])
            assert before > 0 and before + denominators[i] * amount > 0
            for key in incident(i, ("run", lo, lo+1)):
                e, f = key
                idx = offsets[-1]+f if e < 0 else offsets[e]+max(f, 0)
                assert key_of(idx) == key
                additions[idx][i] += amount
                incidences += 1
            if j % 128 == 127:
                incident.cache_clear()
        sums = list(accumulate((amt for _, _, amt in changes), initial=0))
        totals[i] += sums[-1]
        assert totals[i] > 0
        for idx, box in enumerate(sides):
            for kind, *args in box[i]:
                if kind == "run":
                    lo, hi = args
                    widths[idx][i] += denominators[i] * (sums[bisect_left(starts, hi)] -
                                                         sums[bisect_left(starts, lo)])
            assert widths[idx][i] > 0
        incident.cache_clear()
    print("Intervals, negative changes, incidences with old boxes",
          list(map(len, moves)), sum(v < 0 for row in moves for _, _, v in row),
          incidences, flush=True)
    return totals, widths, cert["exponent_interval"]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    base.verify(extend=partial(packing.widened.check_unions, reweight=reweight_intervals))
