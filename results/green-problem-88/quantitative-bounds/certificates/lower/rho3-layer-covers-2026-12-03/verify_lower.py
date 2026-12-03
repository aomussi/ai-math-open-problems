"""Verify widened sides, their old-box incidences and the pressure of the entire packing."""
from collections import defaultdict
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path


HERE = Path(__file__).resolve().parent
source = HERE.parent / "rho3-layer-orders-2026-12-03" / "verify_lower.py"
spec = spec_from_file_location("interval_packing", source)
base = module_from_spec(spec)
spec.loader.exec_module(base)


def check_unions(rows, labels, scale, denominators, incident, get_box, key_of, hull, side_mass, additions,
                 reweight=None):
    cert = base.prior.refit.read_gzip(HERE / "lower.json.gz")
    weights = cert["weights"]
    assert cert["denominator"] == scale and len(weights) == len(rows) == len(labels)
    assert all(type(m) is int and m > 0 for m in weights)
    components = []
    for axis, kind, *args in cert["components"]:
        assert type(axis) is int and axis in range(3)
        assert (kind, len(args)) in (("tag", 1), ("run", 2)) and all(type(a) is int for a in args)
        side = (kind, *args)
        assert side_mass(axis, side) > 0
        components.append((axis, side))
    assert len(set(components)) == len(components)

    sides = [[[v] for v in original] for original in labels]
    for n, axis, ids in cert["extensions"]:
        assert type(n) is int and 0 <= n < len(rows)
        assert type(axis) is int and axis in range(3) and axis != rows[n][0]
        assert ids and all(type(j) is int and 0 <= j < len(components) for j in ids)
        enlarged = sides[n][axis]
        for j in ids:
            i, part = components[j]
            assert i == axis and not any(base.overlaps(v, part) for v in enlarged)
            enlarged.append(part)

    bounds = [[(min(hull(v)[0] for v in side), max(hull(v)[1] for v in side))
               for side in row] for row in sides]
    totals = [scale]*3
    widths = []
    old_checks = donor_checks = 0
    for n, row in enumerate(rows):
        k, _, _, _, old_mass, donors = row
        i, j = (k+1) % 3, (k+2) % 3
        point = bounds[n]

        def ordered(key, u, v):
            box = get_box(key)
            return (point[u][1] < box[u].lo and point[v][1] < box[v].lo
                    or point[u][0] > box[u].hi and point[v][0] > box[v].hi)

        for u, v in ((i, j), (j, i)):
            hits = set().union(*(incident(u, part) for part in sides[n][u]))
            for key in hits:
                assert ordered(key, v, k), (n, u, key)
            old_checks += len(hits)
        for idx in donors:
            assert ordered(key_of(idx), i, j), (n, idx)
            additions[idx][k] += weights[n]-old_mass
        donor_checks += len(donors)
        totals[k] += weights[n]
        w = [0]*3
        w[k] = denominators[k]*weights[n]
        for u in (i, j):
            w[u] = scale*sum(side_mass(u, part) for part in sides[n][u])
        widths.append(tuple(w))

    # Index possible collisions by actual symbols. Ordinary intervals can overlap even
    # when their descriptions are different. New symbols are private to their own box.
    contacts = set()
    for axis in range(3):
        owners = defaultdict(set)
        runs = []
        for n, row in enumerate(sides):
            for part in row[axis]:
                if part[0] == "tag":
                    owners[part[1]].add(n)
                elif part[0] == "run":
                    runs.append((*part[1:], n))
        for group in owners.values():
            contacts.update(combinations(sorted(group), 2))
        active = []
        for l, h, n in sorted(runs):
            active = [(stop, a) for stop, a in active if stop > l]
            for _, a in active:
                assert a != n
                contacts.add((min(n, a), max(n, a)))
            active.append((h, n))
    for a, b in contacts:
        first, second = bounds[a], bounds[b]
        assert (sum(u[1] < v[0] for u, v in zip(first, second)) >= 2
                or sum(v[1] < u[0] for u, v in zip(first, second)) >= 2), (a, b)
    print("Expanded boxes, component additions, distinct new-box contacts",
          len({n for n, _, _ in cert["extensions"]}), sum(len(v) for _, _, v in cert["extensions"]),
          len(contacts), flush=True)
    print("Rechecked shared sides and donor incidences", old_checks, donor_checks, flush=True)
    if reweight is not None:
        return reweight(rows, sides, weights, scale, denominators, incident, key_of, side_mass,
                        additions, totals, widths)
    return totals, widths, cert["exponent_interval"]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    base.verify(extend=check_unions)
