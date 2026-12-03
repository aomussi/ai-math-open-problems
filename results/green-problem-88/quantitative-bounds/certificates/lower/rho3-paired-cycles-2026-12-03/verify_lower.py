"""Reweight individual ordinary cells and marked symbols in the verified packing."""
import json
from bisect import bisect_left
from collections import defaultdict
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from itertools import accumulate
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
spec = spec_from_file_location("widened_sides", ROOT / "rho3-layer-covers-2026-12-03" / "verify_lower.py")
widened = module_from_spec(spec)
spec.loader.exec_module(widened)


def reweight(rows, sides, weights, scale, denominators, incident, key_of, side_mass, additions,
             totals, widths, *, certificate=HERE / "lower.json.gz"):
    cert = widened.base.prior.refit.read_gzip(certificate)
    assert cert["denominator"] == scale
    template = json.loads((ROOT / "rho3-type-regularization-2026-12-03" / "blocks-4224.json").read_text())
    packing = json.loads((ROOT / "rho3-shared-coordinate-2026-12-03" / "packing-900.json").read_text())
    size = len(template["blocks"])
    refined = {e for e, _, _ in packing["refinements"]}
    offsets = list(accumulate((size if e in refined else 1 for e in range(size)), initial=0))

    def index(key):
        e, j = key
        idx = offsets[-1]+j if e < 0 else offsets[e]+max(0, j)
        assert key_of(idx) == key
        return idx

    delta = {}
    for axis, kind, symbol, amt in cert["atoms"]:
        key = axis, kind, symbol
        assert key not in delta and type(axis) is int and axis in range(3)
        assert kind in ("run", "tag", "fresh") and type(symbol) is int and symbol >= 0
        assert type(amt) is int and amt != 0
        delta[key] = amt

    # Sum increments for all previously built boxes, independently recovering the incidences.
    # For a fresh symbol its original box and the certified donors are its full support.
    checked = defaultdict(int)
    tag_delta = defaultdict(int)
    cells = [[] for _ in range(3)]
    changed_widths = [list(w) for w in widths]
    incident.cache_clear()
    for num, ((axis, kind, symbol), amt) in enumerate(delta.items()):
        totals[axis] += amt
        if kind == "fresh":
            assert symbol < len(rows) and rows[symbol][0] == axis and weights[symbol]+amt > 0
            donors = rows[symbol][-1]
            changed_widths[symbol][axis] += denominators[axis]*amt
            checked[kind] += len(donors)+1
        else:
            part = ("tag", symbol) if kind == "tag" else ("run", symbol, symbol+1)
            assert scale*side_mass(axis, part)+denominators[axis]*amt > 0
            donors = [index(key) for key in incident(axis, part)]
            checked[kind] += len(donors)
            if kind == "tag":
                tag_delta[axis, symbol] = amt
            else:
                cells[axis].append((symbol, amt))
        for idx in donors:
            additions[idx][axis] += amt
        if num % 256 == 255:
            incident.cache_clear()

    # The added boxes have sides made of disjoint intervals, tags, or a single fresh symbol.
    positions, prefixes = [], []
    for row in cells:
        row.sort()
        positions.append([t for t, _ in row])
        prefixes.append(list(accumulate((m for _, m in row), initial=0)))
    for n, box in enumerate(sides):
        for axis, side in enumerate(box):
            amt = 0
            for kind, *args in side:
                if kind == "tag":
                    amt += tag_delta[axis, args[0]]
                elif kind == "run":
                    lo, hi = (bisect_left(positions[axis], t) for t in args)
                    amt += prefixes[axis][hi]-prefixes[axis][lo]
                else:
                    assert kind == "fresh" and axis == rows[n][0] and args[0] == n
            changed_widths[n][axis] += denominators[axis]*amt
            assert changed_widths[n][axis] > 0
    assert min(totals) > 0
    print("Changed symbols, negative increments, old/donor incidences", len(delta),
          sum(amt < 0 for amt in delta.values()), dict(checked), flush=True)
    return totals, changed_widths, cert["exponent_interval"]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    widened.base.verify(extend=partial(widened.check_unions, reweight=reweight))
