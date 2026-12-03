"""Check shared physical intervals and every term of the extended box construction."""
from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import accumulate, combinations
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


prior = load("singleton_packing", ROOT / "rho3-hereditary-cycles-2026-12-03" / "verify_lower.py")
from crosscheck import TemplateAxis, members


def overlaps(first, second):
    if first[0] != second[0]:
        return False
    if first[0] == "run":
        return first[1] < second[2] and second[1] < first[2]
    return first == second


def existing_triples(declared, geometry, incident, get_box):
    """Rule out a further point using only the tested old symbols, including whole runs."""
    p = geometry.base
    sides = set(declared)
    sides.update((i, ("tag", j)) for j, (i, _, _) in enumerate(p.markers))
    sides = sorted(sides)
    axes = [[v for v, (i, _) in enumerate(sides) if i == a] for a in range(3)]
    tokens, profiles = [], []
    for i, side in sides:
        boxes = incident(i, side)
        if side[0] == "tag":
            tokens.append(2*geometry.cuts[side[1]])
        else:
            _, l, h = side
            assert all(not l < geometry.cuts[j] < h for j, (a, _, _) in enumerate(p.markers) if i == a)
            for key in boxes:
                covered = sum(max(0, min(h, b)-max(l, a)) for a, b in get_box(key)[i].runs)
                assert covered == h-l
            tokens.append(2*l+1)
        profiles.append([tuple((s.lo, s.hi) for s in get_box(key)) for key in boxes])
        if len(tokens) % 40 == 0:
            geometry.initial.cache_clear()
    gaps = {}
    for k in range(3):
        i, j = (k+1) % 3, (k+2) % 3
        profiles_by_axis = {}
        for u, v in ((i, j), (j, i)):
            for s in axes[u]:
                row = sorted((*box[v], *box[k]) for box in profiles[s])
                assert all(a[1] < b[0] and a[3] < b[2] for a, b in zip(row, row[1:]))
                profiles_by_axis[s] = ([r[0] for r in row], row)
        def allowed(s, b):
            starts, row = profiles_by_axis[s]
            idx = bisect_right(starts, b)
            if idx and row[idx-1][1] >= b:
                return 1, 0
            return row[idx-1][3] if idx else -1, row[idx][2] if idx < len(row) else 2*p.unit+2
        for s in axes[i]:
            for t in axes[j]:
                l1, h1 = allowed(s, tokens[t])
                if l1 >= h1:
                    continue
                l2, h2 = allowed(t, tokens[s])
                lo, hi = max(l1, l2), min(h1, h2)
                if lo+1 < hi:
                    gaps[k, s, t] = lo, hi
    first = possible = 0
    for (k, b, c), (lo, hi) in gaps.items():
        if k != 0:
            continue
        for a in axes[0]:
            if lo < tokens[a] < hi:
                first += 1
                l1, h1 = gaps.get((1, c, a), (1, 0))
                l2, h2 = gaps.get((2, a, b), (1, 0))
                possible += l1 < tokens[b] < h1 and l2 < tokens[c] < h2
    counts = [len(v) for v in axes]
    print("Old coordinate classes, gaps, triples after two incidence tests, final",
          counts, len(gaps), first, possible, flush=True)
    assert (counts, len(gaps), first, possible) == ([536, 531, 541], 1875, 748, 0)


def verify(only_existing=False, extend=None):
    original = load("original_pressure", prior.PREVIOUS / "verify.py")
    old = prior.refit.read_gzip(prior.PREVIOUS / "certificate.json.gz")
    extra = prior.refit.read_gzip(ROOT / "rho3-path-correlation-2026-12-03" / "masses.json.gz")
    single = prior.refit.read_gzip(ROOT / "rho3-hereditary-cycles-2026-12-03" / "certificate.json.gz")
    cert = prior.refit.read_gzip(HERE / "lower.json.gz")
    g = prior.Packing()
    p = g.base
    modified = g.configured(old)
    print("Base comparisons", original.verify_boxes(g, modified), flush=True)
    base_count, additions = prior.verify_geometry(g, modified, single["boxes"])
    scale = single["denominator"]
    assert type(scale) is int and scale == cert["denominator"] > 0
    offsets = list(accumulate((p.size if e in p.refined else 1 for e in range(p.size)), initial=0))
    axes = [TemplateAxis(p, i) for i in range(3)]
    incidences = defaultdict(set)
    for key, tags in g.old_tags.items():
        for tag in tags:
            incidences[tag].add(key)
    for key, box in modified.items():
        for side in box:
            for tag in side.tags:
                incidences[tag].add(key)

    @lru_cache(maxsize=32000)
    def get_box(key):
        return modified.get(key) or g.initial(key)

    def key_of(idx):
        if idx >= offsets[-1]:
            return -1, idx-offsets[-1]
        e = bisect_right(offsets, idx)-1
        return e, idx-offsets[e] if e in p.refined else -1

    @lru_cache(maxsize=None)
    def incident(i, side):
        if side[0] == "tag":
            return incidences[side[1]]
        _, l, h = side
        # Entire interval against the original parents and their refined children.
        parents = axes[i].relations(((l, h),), l, h, p.D, False)[0]
        found = set()
        for e in members(parents):
            if e not in p.refined:
                found.add((e, -1))
                continue
            a, b = p.offset(e, i, l), p.offset(e, i, h)
            assert a < b
            order, reverse = p.refined[e]
            hits = axes[order[i]].relations(((a, b),), a, b, p.widths[e][i], reverse)[0]
            found.update((e, child) for child in members(hits))
        for j, (axis, _, box) in enumerate(p.markers):
            if i != axis and any(l < b and a < h for a, b in box[i]):
                found.add((-1, j))
        for axis, a, b, e, child in old["interval_additions"]:
            if i == axis and l < b and a < h:
                found.add((e, child))
        return found

    def hull(side):
        if side[0] == "tag":
            token = 2*g.cuts[side[1]]
            return token, token
        if side[0] == "run":
            return 2*side[1]+1, 2*side[2]-1
        token = 2*side[2]+1
        return token, token

    den, old_stream = prior.new_widths(g, old, extra)
    ms = prior.Measures(g)
    atom = [prior.refit.previous.AtomMeasure(row, p.unit) for row in extra["axes"]]
    base_scale, factors, x = old["weight_denominator"], old["weight_numerators"], extra["denominator"]
    den0 = [w*base_scale for w in ms.total]
    for j, (i, _, _) in enumerate(p.markers):
        den0[i] += (factors[j]-base_scale)*ms.special[j]
    assert den == [d*(x+u.prefix[-1]) for d, u in zip(den0, atom)]

    @lru_cache(maxsize=None)
    def side_mass(i, side):
        if side[0] == "tag":
            j = side[1]
            assert 0 <= j < len(p.markers) and p.markers[j][0] == i
            return x*ms.special[j]*factors[j]
        _, l, h = side
        assert 0 <= l < h <= p.unit
        runs = ((l, h),)
        cont, at, back, total = ms.axis[i]
        return x*base_scale*(back*cont.mass(runs)+total*at.mass(runs)) + den0[i]*atom[i].mass(runs)

    declared = []
    for i, kind, *args in cert["sides"]:
        assert type(i) is int and i in range(3) and all(type(v) is int for v in args)
        assert (kind, len(args)) in (("run", 2), ("tag", 1))
        side = (kind, *args)
        assert side_mass(i, side) > 0
        declared.append((i, side))
    assert len(set(declared)) == len(declared)
    existing_triples(declared, g, incident, get_box)
    if only_existing:
        return

    totals = [scale]*3
    labels, widths, projections = [], [], []
    def record(k, u, v, z, weight):
        i, j = (k+1) % 3, (k+2) % 3
        fresh = ("fresh", len(labels), z)
        row, sides = [None]*3, [0]*3
        row[k], row[i], row[j] = fresh, u, v
        sides[k] = den[k]*weight
        sides[i], sides[j] = scale*side_mass(i, u), scale*side_mass(j, v)
        totals[k] += weight
        labels.append(row)
        projections.append(tuple(map(hull, row)))
        widths.append(tuple(sides))

    for k, s, t, z, weight, _ in single["boxes"]:
        record(k, ("tag", s), ("tag", t), z, weight)
    n_single = len(labels)
    tested = donated = paired = 0
    for k, s, t, z, weight, donors in cert["boxes"]:
        assert all(type(v) is int for v in (k, s, t, z, weight))
        assert k in range(3) and 0 <= z < p.unit and weight > 0
        assert 0 <= s < len(declared) and 0 <= t < len(declared)
        i, j = (k+1) % 3, (k+2) % 3
        assert declared[s][0] == i and declared[t][0] == j
        u, v = declared[s][1], declared[t][1]
        record(k, u, v, z, weight)
        current = projections[-1]
        def ordered(key, a, b):
            box = get_box(key)
            return (current[a][1] < box[a].lo and current[b][1] < box[b].lo
                    or current[a][0] > box[a].hi and current[b][0] > box[b].hi)
        for axis, side, remaining in ((i, u, j), (j, v, i)):
            for key in incident(axis, side):
                assert ordered(key, remaining, k), (axis, side, key)
                tested += 1
        assert len(donors) == len(set(donors))
        for idx in donors:
            assert type(idx) is int and 0 <= idx < base_count
            key = key_of(idx)
            assert any(a <= z < b for a, b in get_box(key)[k].runs)
            assert ordered(key, i, j)
            additions[idx][k] += weight
        donated += len(donors)
        if len(labels) % 40 == 0:
            g.initial.cache_clear()

    for a, b in combinations(range(len(labels)), 2):
        if b < n_single:
            continue
        paired += 1
        if any(overlaps(u, v) for u, v in zip(labels[a], labels[b])):
            p1, p2 = projections[a], projections[b]
            assert (sum(u[1] < v[0] for u, v in zip(p1, p2)) >= 2
                    or sum(u[0] > v[1] for u, v in zip(p1, p2)) >= 2), (a, b)
    print("Boxes added, interval/marker comparisons, donor incidences, pairs",
          len(labels)-n_single, tested, donated, paired, flush=True)

    bracket = cert["exponent_interval"]
    if extend is not None:
        totals, widths, bracket = extend(single["boxes"] + cert["boxes"], labels, scale, den,
                                         incident, get_box, key_of, hull, side_mass, additions)

    def stream():
        count = 0
        for idx, side_widths in enumerate(old_stream):
            delta = additions.pop(idx, (0, 0, 0))
            yield tuple(scale*w+d*t for w, d, t in zip(side_widths, den, delta))
            count += 1
        assert count == base_count and not additions
        yield from widths

    return original.verify_pressure([d*t for d, t in zip(den, totals)], stream(),
                                    bracket, expected_count=base_count+len(labels))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    assert sys.argv[1:] in ([], ["--only-existing"])
    verify(bool(sys.argv[1:]))
