"""Check the three-axis box tests and the complete six-bin certificate."""
from array import array
from fractions import Fraction
from itertools import permutations, product
from math import floor, prod
from pathlib import Path
import gzip
import json
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "grid-path-sections-bound"))
from verify_path_functions import path_features
from verify_split_averages import power, scores


def dyadic_bound(exponent, upper):
    assert exponent >= 0
    return power.bound(Fraction(1, 2), exponent, upper) if exponent else Fraction(1)


def masks(number):
    assert type(number) is int and 0 <= number < 63
    return frozenset(i for i in range(6) if (number+1) & (1 << i))


def box_scores(data, weights, routes, theta):
    # This is the score per axis, in units of 10^-14, before its final floor.
    # A box reward is shared over three axes. Each cost belongs to one axis.
    rewards = {b: Fraction() for b in product(range(6), repeat=3)}
    costs = [Fraction() for _ in range(len(routes)*6)]
    total = Fraction()
    for record in data["boxes"]:
        a, b, c, first, second, k, coefficient = record
        assert all(type(i) is int for i in record)
        assert first in range(3) and second in range(3) and first != second
        assert k <= 0 and coefficient > 0
        blocks = [masks(i) for i in (a, b, c)]
        sizes = [sum(weights[i] for i in block) for block in blocks]
        cap = power.bound(prod(sizes), theta, True)
        t = Fraction(-k, 64)
        slopes = [Fraction() for _ in range(3)]
        slopes[first] = theta / dyadic_bound(t*(1-theta), False)
        slopes[second] = (1-theta)*dyadic_bound(t*theta, True)
        scale = Fraction(coefficient*power.UNIT, 10**18)
        total += scale
        for i, j, h in permutations(range(3)):
            for reverse in (False, True):
                u, v, w = [frozenset(5-y for y in blocks[z]) if reverse else blocks[z]
                           for z in (i, j, h)]
                for cell in product(u, v, w):
                    rewards[cell] += scale/36
                penalty = scale*cap*slopes[i]/(12*sizes[i])
                if not penalty:
                    continue
                target = set(product(v, w))
                for index, path in enumerate(routes):
                    if target.intersection(path):
                        for x in u:
                            costs[x*len(routes)+index] += penalty
    return rewards, costs, total


def exhaustive_minimum(edges, local):
    # The independent enumerator constructs its own paths and visits every triple.
    # This bound covers all partial sums in the six additions in C++.
    assert array("q").itemsize == 8
    maximum = max(max(abs(min(row)), abs(max(row))) for table in (edges, local) for row in table)
    assert 6*maximum < 2**63
    with tempfile.TemporaryDirectory() as workspace:
        tables = Path(workspace) / "tables"
        with tables.open("wb") as output:
            for matrix in (edges, local):
                for row in matrix:
                    array("q", row).tofile(output)
        binary = Path(workspace) / "enumerate"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17", str(HERE / "enumerate.cpp"),
                        "-o", str(binary)], check=True)
        run = subprocess.run([str(binary), str(tables)], capture_output=True, text=True, check=True)
    bound, count = map(int, run.stdout.split())
    return Fraction(bound, power.UNIT), count


def main(exponent=None):
    data = json.loads((HERE / "certificate.json").read_text())
    d = Fraction(data["exponent"] if exponent is None else exponent)
    assert Fraction(3, 2) < d < 2
    base = power.read_gzip(HERE.parent / "grid-path-sections-bound/weighted-boundary-certificate.json.gz")
    assert base["original_indicators"] is False and base["coefficient_scale"] == 10**18
    coefficients = data["weights"]
    assert len(coefficients) == len(base["tests"])
    assert all(type(x) is int and x >= 0 for x in coefficients)
    base["tests"] = [[a, *row[1:]] for a, row in zip(coefficients, base["tests"]) if a]
    base["probe_coefficients"] = data["probes"]
    base["bin_terms"] = data["bin_terms"]
    features = path_features(base)
    with gzip.open(HERE / "path-increments.json.gz", "rt") as stream:
        changes = json.load(stream)
    assert len(changes) == len(features["features"]) == 1512 and features["feature_scale"] == 10**9
    for row, delta in zip(features["features"], changes):
        assert len(delta) == 17 and all(type(v) is int for v in delta)
        row[5:] = [a+b for a, b in zip(row[5:], delta)]
    edges, local, routes, counts = scores(d, features, base)
    weights = [Fraction(x, sum(counts)) for x in counts]
    assert len(routes) == 252 and weights == weights[::-1]
    reward, penalty, total = box_scores(data, weights, routes, d/3)
    for i, row in enumerate(local):
        x = i//len(routes)
        for y, z in product(range(6), repeat=2):
            row[6*y+z] += floor(reward[x, y, z]-penalty[i])

    lower, count = power.minimum(edges, local, routes)
    assert (lower, count) == exhaustive_minimum(edges, local)
    assert count == 139_207_960 and power.UNIT == 10**14
    print("exponent", d, "triples", count, "ordinary lower bound", lower,
          "score units", lower*power.UNIT, flush=True)
    assert lower > 0
    r = 3/d-1
    coarse, fine, v = Fraction(1, 300), Fraction(1, 5000), Fraction(189, 500)
    assert power.bound(coarse, 2-d, False) > (1+coarse)/2
    assert v >= r/(1+r) and (1+r)*v*v-r*v > coarse
    assert power.bound(fine, 2-d, False) > v
    atom = Fraction(1, 2**23)
    assert power.bound(fine, d, True) < atom < fine < min(weights)
    # The common uniform variable preserves the variance inequality. For the
    # remaining product tests it costs at most their oscillation on 75 points.
    coupling = 5 * power.bound(fine, d-1, True)
    assert 2*coupling < r
    q = 3/(3-d)
    oscillation = total/power.UNIT + q*Fraction(sum(coefficients), base["coefficient_scale"])
    loss = 75*atom*oscillation
    margin = lower-loss
    assert margin > 0
    print("nonzero variance probes", sum(bool(i) for i in data["probes"]),
          "power tests", len(base["tests"]), "boxes", len(data["boxes"]), flush=True)
    print("single-grid loss", loss, "margin", margin, float(margin), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python3 verify.py [exponent]")
    main(*sys.argv[1:])
