"""Verify a nested packing, six extra blocks, and its pressure with integer arithmetic."""

from fractions import Fraction
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import accumulate, combinations
import json
from math import comb, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "rho3-type-regularization-2026-12-03" / "blocks-4224.json"
SOURCE = HERE.parent / "rho3-transfer-2026-12-03" / "verify_blocks.py"
SPEC = spec_from_file_location("cartesian_verifier", SOURCE)
standard = module_from_spec(SPEC)
SPEC.loader.exec_module(standard)
AXES = range(3)
LO = Fraction("1.55988349643984")
HI = Fraction("1.55988349643988")


def merge(runs):
    merged = []
    for lo, hi in sorted(runs):
        if hi <= lo:
            continue
        if merged and lo <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
        else:
            merged.append((lo, hi))
    return tuple(merged)


def without(runs, removed):
    removed = merge(removed)
    remaining = []
    for lo, hi in runs:
        cursor = lo
        for a, b in removed:
            if b <= cursor:
                continue
            if a >= hi:
                break
            if cursor < a:
                remaining.append((cursor, a))
            cursor = max(cursor, b)
        if cursor < hi:
            remaining.append((cursor, hi))
    return tuple(remaining)


def length(runs):
    return sum(hi - lo for lo, hi in runs)


def reflect(runs, scale):
    return tuple((scale - b, scale - a) for a, b in reversed(runs))


def place(parent, intervals, denominator):
    """Place fractions with denominator D along the ordered union of parent intervals."""
    w = length(parent)
    children = []
    offset = 0
    for p, q in parent:
        end = offset + (q - p) * denominator
        for a, b in intervals:
            lo, hi = max(offset, a * w), min(end, b * w)
            if lo < hi:
                children.append((p * denominator + lo - offset, p * denominator + hi - offset))
        offset = end
    return merge(children)


def overlap(p, q):
    i = j = 0
    while i < len(p) and j < len(q):
        a, b = p[i]
        c, d = q[j]
        if b <= c:
            i += 1
        elif d <= a:
            j += 1
        else:
            return True
    return False


def relation(p, q):
    # Integers denote new atoms inserted at cuts; interval unions contain only old atoms.
    if isinstance(p, int):
        if isinstance(q, int):
            return p != q, int(p > q) - int(p < q)
        return True, int(p >= q[-1][1]) - int(p <= q[0][0])
    if isinstance(q, int):
        disjoint, sign = relation(q, p)
        return disjoint, -sign
    sign = int(p[0][0] >= q[-1][1]) - int(p[-1][1] <= q[0][0])
    return bool(sign) or not overlap(p, q), sign


def compatible(p, q):
    relations = [relation(u, v) for u, v in zip(p, q)]
    signs = [sign for _, sign in relations]
    return all(disjoint for disjoint, _ in relations) or signs.count(1) >= 2 or signs.count(-1) >= 2


def build(base, cert):
    D = base["denominator"]
    units = D**2
    pref = [list(accumulate(w, initial=0)) for w in base["axis_widths"]]
    boxes = [tuple(merge((pref[i][l], pref[i][r]) for l, r in p[i]) for i in AXES)
             for p in base["blocks"]]
    scheme = {}
    for e in cert["extensions"]:
        for name, order, reverse in (("E", "eo", "er"), ("F", "fo", "fr")):
            axes = tuple(e[order])
            assert sorted(axes) == list(AXES)
            orientation = axes, bool(e[reverse]) ^ bool(e["mirrored"])
            assert scheme.setdefault(e[name], orientation) == orientation

    nested = {}
    old = []
    for no, p in enumerate(boxes):
        if no not in scheme:
            old.append(tuple(tuple((l * D, r * D) for l, r in axis) for axis in p))
            continue
        axes, rev = scheme[no]
        children = []
        for child in boxes:
            coordinates = [reflect(child[j], D) if rev else child[j] for j in axes]
            placed = tuple(place(p[i], coordinates[i], D) for i in AXES)
            assert all(length(placed[i]) == length(p[i]) * length(coordinates[i]) for i in AXES)
            children.append(placed)
        old.extend(children)
        nested[no] = children

    additions = []
    factors = []
    for spec in cert["extensions"]:
        a, b, c = (spec[k] for k in ("a", "b", "c"))
        assert sorted((a, b, c)) == list(AXES)
        reversed_outer = spec["mirrored"]
        cut = spec["t"] if reversed_outer else units - spec["t"]
        assert 0 < cut < units
        y = ((0, pref[b][1] * D),) if reversed_outer else ((pref[b][-2] * D, units),)
        k = spec["cutoff"]
        if reversed_outer:
            up = pref[c][len(pref[c]) - 1 - k]
            z = merge((l * D, min(r, up) * D) for l, r in boxes[spec["E"]][c])
        else:
            low = pref[c][k]
            z = merge((max(l, low) * D, r * D) for l, r in boxes[spec["E"]][c])

        for root, tag, side in ((spec["F"], b, -1), (spec["E"], c, 1)):
            expected = -side if reversed_outer else side
            forbidden = (run for child in nested[root] if relation(cut, child[a])[1] != expected
                         for run in child[tag])
            if tag == b:
                y = without(y, forbidden)
            else:
                z = without(z, forbidden)
        assert length(y) == spec["y"] > 0 and length(z) == spec["z"] > 0
        extra = [None] * 3
        extra[a], extra[b], extra[c] = cut, y, z
        additions.append(tuple(extra))
        factors.append(Fraction(length(y) * length(z), units**2))

    assert all(compatible(p, q) for p in additions for q in old)
    assert all(compatible(p, q) for p, q in combinations(additions, 2))
    assert len(old) == len(boxes) + len(scheme) * (len(boxes) - 1)
    return scheme, old, additions, factors


def raw_power(ratio, theta, upper):
    return standard.power(ratio.numerator, ratio.denominator, theta, upper)


def pressure(d, upper, volumes, den, refined, ratios, new_factors, scale_old):
    theta = d / 3
    scale = standard.SCALE
    divide = standard.ceildiv if upper else lambda n, k: n // k
    terms = [standard.power(v, den, theta, upper) for v in volumes]
    total = sum(terms)
    parents = sum(terms[j] for j in refined)
    unaffected = sum(w for j, w in enumerate(terms) if j not in refined)
    nested = unaffected + divide(parents * total, scale)
    pressure_old = divide(raw_power(scale_old, theta, upper) * nested, scale)
    return pressure_old + sum(raw_power(scale_old * r * f, theta, upper) for r, f in zip(ratios, new_factors))


def main():
    data = BASE.read_bytes()
    assert sha256(data).hexdigest() == "8ff7e3857300e29be12d22ae8e9e38cf1aac5fbf8bd423d3a6a85db9d3c8093e"
    base = json.loads(data)
    cert = json.loads((HERE / "corners.json").read_text())
    volumes, den, pairs, _ = standard.verified_volumes(base)
    refined, old, additions, factors = build(base, cert)
    exts = cert["extensions"]
    K = cert["ratio_denominator"]
    ratios = [Fraction(e["R"], K) for e in exts]
    assert all(0 < r < 1 for r in ratios)
    old_scale = 1 / prod(1 + sum(r for r, e in zip(ratios, exts) if e["a"] == i) for i in AXES)
    args = volumes, den, refined, ratios, factors, old_scale
    lower = pressure(LO, False, *args)
    upper = pressure(HI, True, *args)
    assert upper < standard.SCALE < lower
    print("Base pairs checked:", pairs, "refined parents:", len(refined), "total blocks:", len(old) + len(additions))
    print("Additional pairs checked:", len(additions) * len(old) + comb(len(additions), 2))
    print("Root bounds:", float(LO), float(HI))
    print("Integer margins at scale 10^66:", lower - standard.SCALE, standard.SCALE - upper)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    main()
