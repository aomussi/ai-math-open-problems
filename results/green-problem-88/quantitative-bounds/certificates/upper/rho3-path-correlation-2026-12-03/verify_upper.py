"""Verify the six-bin score with path-pair events conditioned on a third bin.

Python checks the two positive definite matrices, all outward roundings and
the minimum score. A separate C++ traversal reads the same integer tables.
"""
from array import array
from collections import defaultdict
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import ceil, floor
from operator import add
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "rho3-ordered-cut-2026-12-03"
spec = spec_from_file_location("ordered_cut_upper", PREVIOUS / "verify_upper.py")
ordered = module_from_spec(spec)
spec.loader.exec_module(ordered)
quantile = ordered.quantile
power = quantile.power
BINS = 6
PATHS = 252
STATES = BINS * PATHS
WEIGHTS = tuple(Fraction(n, 100000) for n in (16693, 16652, 16655, 16655, 16652, 16693))


def dyadic_upper(exponent):
    if exponent <= 0:
        return quantile.dyadic_bound(-exponent, True)
    return 1 / quantile.dyadic_bound(exponent, False)


def pair_penalties(records, theta, symmetries):
    bonuses = [defaultdict(int) for _ in WEIGHTS]
    costs = [Fraction() for _ in range(STATES)]
    total = 0
    for a, b, mask, k, left, right, units in records:
        assert all(type(t) is int for t in (a, b, mask, k, units))
        assert a in range(BINS) and b in range(BINS) and 0 < mask < 1 << BINS and units > 0
        for subset in (left, right):
            assert subset and subset == sorted(set(subset))
            assert all(type(s) is int and 0 <= s < PATHS for s in subset)
        bins = [j for j in range(BINS) if mask & (1 << j)]
        cap = power.bound(WEIGHTS[a]*WEIGHTS[b]*sum(WEIGHTS[j] for j in bins), theta, True)
        t = Fraction(k, 64)
        alpha = cap*theta*dyadic_upper(t*(theta-1))/WEIGHTS[a]
        beta = cap*(1-theta)*dyadic_upper(t*theta)/WEIGHTS[b]
        total += 12*units
        # Each orbit consists of three cyclic permutations and four transforms.
        # The cyclic sum is performed during enumeration. Each edge table has
        # one unconditional cost at each endpoint and a reward in selected bins.
        for transform, reverse, swap in zip((range(STATES), *symmetries),
                                             (False, True, False, True),
                                             (False, False, True, True)):
            first = [transform[a*PATHS+i] for i in left]
            second = [transform[b*PATHS+j] for j in right]
            for u in first:
                costs[u] += units*alpha
            for v in second:
                costs[v] += units*beta
            if swap:
                first, second = second, first
            keys = [u*STATES+v for u in first for v in second]
            for j in bins:
                table = bonuses[BINS-1-j if reverse else j]
                for key in keys:
                    table[key] += units
    return bonuses, costs, total


def make_tables(data, d, features, paths):
    symmetries = power.geometry(paths)
    assert features["feature_scale"] > 0 and type(features["feature_scale"]) is int
    assert len(features["features"]) == STATES
    assert all(len(row) == 22 and all(type(x) is int for x in row) for row in features["features"])
    assert all(data["diagonal"][i][j] == data["diagonal"][j][i]
               for i, j in product(range(22), repeat=2))
    gram = ordered.gram_edges(data, d, features, WEIGHTS, symmetries)
    flat = array("q")
    for row in gram:
        flat.extend(row)
    del gram
    rewards, box_costs, box_units = quantile.box_scores(data, WEIGHTS, paths, d/3)
    bonuses, costs, pair_units = pair_penalties(data["pair_tests"], d/3, symmetries)
    edges = []
    for extra in bonuses:
        table = array("q", flat)
        for key, units in extra.items():
            table[key] += units
        edges.append(table)
    potentials = data["bin_terms"]
    assert len(potentials) == BINS and all(type(x) is int for x in potentials)
    center = sum(w*h for w, h in zip(WEIGHTS, potentials))
    local = []
    for state in range(STATES):
        a = state // PATHS
        offset = floor(power.UNIT*(center-potentials[a])/10**18) - ceil(costs[state])
        local.append([offset + floor(rewards[a,b,c]-box_costs[state])
                      for b, c in product(range(BINS), repeat=2)])
    return edges, local, box_units + pair_units


def minimum(edges, local, paths):
    cells = {}
    for a, b, c in product(range(BINS), repeat=3):
        cells[a,b,c] = [(a*PATHS+i, local[a*PATHS+i][b*BINS+c])
                        for i, path in enumerate(paths) if (b, c) in path]
    best, count = None, 0
    for a, b, c in product(range(BINS), repeat=3):
        first, second, third = cells[a,b,c], cells[b,c,a], cells[c,a,b]
        count += len(first)*len(second)*len(third)
        middle = [[edges[a][j*STATES+k]+vj for k, _ in third] for j, vj in second]
        for i, vi in first:
            closing = [edges[b][k*STATES+i]+vk for k, vk in third]
            for (j, _), row in zip(second, middle):
                value = vi + edges[c][i*STATES+j] + min(map(add, row, closing))
                if best is None or value < best:
                    best = value
    return best, count


def independent_minimum(edges, local):
    maximum = max(max(abs(min(row)), abs(max(row))) for row in [*edges, *local])
    assert array("q").itemsize == 8 and 6*maximum < 2**63
    with tempfile.TemporaryDirectory() as workspace:
        binary = Path(workspace) / "enumerate"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        str(HERE / "enumerate.cpp"), "-o", str(binary)], check=True)
        with subprocess.Popen([str(binary)], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as run:
            with run.stdin as stream:
                for table in edges:
                    table.tofile(stream)
                for row in local:
                    array("q", row).tofile(stream)
            report = run.stdout.read()
            status = run.wait()
            if status != 0:
                raise subprocess.CalledProcessError(status, run.args, output=report)
    return tuple(map(int, report.split()))


def verify(data=None, features=None):
    if data is None:
        data = json.loads((HERE / "certificate.json").read_text())
    if features is None:
        features = power.read_gzip(HERE / "features.json.gz")
    d = Fraction(data["exponent"])
    assert Fraction(3, 2) < d < 2 and sum(WEIGHTS) == 1 and power.UNIT == 10**14
    paths = power.paths()
    assert len(paths) == PATHS
    edges, local, total_units = make_tables(data, d, features, paths)
    minimum_units, count = minimum(edges, local, paths)
    assert (minimum_units, count) == independent_minimum(edges, local)
    assert count == 139_207_960
    r = 3/d-1
    coarse, fine, cutoff = Fraction(1, 300), Fraction(1, 5000), Fraction(189, 500)
    assert power.bound(coarse, 2-d, False) > (1+coarse)/2
    assert cutoff >= r/(1+r) and (1+r)*cutoff**2-r*cutoff > coarse
    assert power.bound(fine, 2-d, False) > cutoff
    atom = Fraction(1, 2**23)
    assert power.bound(fine, d, True) < atom < fine < min(WEIGHTS)
    assert 10*power.bound(fine, d-1, True) < r
    loss = 75*atom*total_units/power.UNIT
    margin = Fraction(minimum_units, power.UNIT)-loss
    print("Exponent", d, "pair tests", len(data["pair_tests"]), "path triples", count)
    print("Minimum in units of 1e-14", minimum_units, "sum of coefficients", total_units/power.UNIT)
    print("Boundary loss", loss, "margin", margin, float(margin), flush=True)
    assert margin > 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
