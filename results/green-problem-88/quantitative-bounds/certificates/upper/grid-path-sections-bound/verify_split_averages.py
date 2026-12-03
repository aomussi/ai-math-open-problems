"""Check a one-configuration grid bound using averaged split-corner scores."""

from array import array
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
import json
import os
from pathlib import Path
import subprocess
import tempfile

from verify_conditioned_variance import ROOT, add_probes, joint, power
from verify_boundary_projections import boundary_edge_bound

HERE = Path(__file__).resolve().parent
WEIGHTED = ROOT / "rho3-balanced-packing-2026-12-03"


def scores(exponent, features=None, certificate=None):
    spec = spec_from_file_location("weighted_bin_verifier", WEIGHTED / "verify_upper.py")
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    data = certificate if certificate is not None else power.read_gzip(WEIGHTED / "upper-certificate.json.gz")
    gram = power.read_gzip(joint.HERE / "upper-certificate.json.gz")
    first = json.loads((power.BASE / "path-caps.json").read_text())
    counts = first["bin_counts"]
    assert counts == [16693,16652,16655,16655,16652,16693]
    weights = [Fraction(k, sum(counts)) for k in counts]
    routes = power.paths()
    assert len(routes) == 252 and power.Q == 6 and power.UNIT == 10**14
    geometry = power.geometry(routes)
    edges = joint.gram_edges(gram, exponent, weights, first, geometry, len(routes), features)
    original = gram["tests"] if data["original_indicators"] else []
    local = power.local_scores(dict(gram, tests=original, bin_terms=[0]*6),
                               weights, geometry, len(routes), exponent)
    old = power.read_gzip(HERE / "two-path-probes.json.gz")
    coefficients = data["probe_coefficients"]
    assert len(coefficients) == len(old["probes"])
    assert all(type(k) is int and k >= 0 for k in coefficients)
    probes = [[k,h,f] for k, (_,h,f) in zip(coefficients, old["probes"]) if k]
    extra = dict(feature_scale=old["feature_scale"], coefficient_scale=data["coefficient_scale"],
                 probes=probes, bin_terms=data["bin_terms"])
    add_probes(edges, local, extra, counts, geometry, 3/exponent-1, len(routes))
    module.weighted_tests(local, data, weights, geometry, len(routes), exponent)
    return edges, local, routes, counts


def mark_constraints():
    def index(i, a, b):
        return 25*i+5*a+b
    for k in (2,3,4,5):
        family = list(combinations(range(5), k))
        for sets in product(family, repeat=3):
            edges = [index(i,a,b) for i in range(3)
                     for a in sets[(i+1)%3] for b in sets[(i+2)%3]]
            yield edges, boundary_edge_bound(k)
    for i in range(3):
        for a, b in product(range(5), repeat=2):
            for c, d in combinations(range(5), 2):
                # Two triangles sharing a marked projection pair cannot occur.
                edges = [index(i,a,b), index((i+1)%3,b,c), index((i+2)%3,c,a),
                         index((i+1)%3,b,d), index((i+2)%3,d,a)]
                yield edges, 4


def total_charge(charges, multipliers):
    constraints = list(mark_constraints())
    covered = [0]*75
    total = 0
    for label, coefficient in multipliers:
        assert type(label) is int and 0 <= label < len(constraints)
        assert type(coefficient) is int and coefficient >= 0
        indices, bound = constraints[label]
        total += coefficient*bound
        for index in indices:
            covered[index] += coefficient
    return total + sum(max(0,c-v) for c,v in zip(charges*3, covered))


def split_boxes(executable, tables, charges, ordinary, minimum_shift, subdivisions):
    for split_count in (2,3):
        run = subprocess.run([str(executable), str(tables), str(split_count), str(subdivisions)],
                             check=True, text=True, capture_output=True)
        seen = set()
        expected_orders = {(-1,0,1), (-1,1,0)} if split_count == 2 else {
            order for order in product(range(3), repeat=3) if len(set(order)) == 3}
        expected = {(x,y,z,*order) for order in expected_orders
                    for x in range(6-(order[0]>=0)) for y in range(6-(order[1]>=0))
                    for z in range(6-(order[2]>=0))}
        for line in run.stdout.splitlines():
            x,y,z,a,b,c,lower,denominator = map(int,line.split())
            key = (x,y,z,a,b,c)
            assert key in expected and key not in seen
            seen.add(key)
            assert denominator == (2 if split_count == 2 else 6)*subdivisions**split_count
            cost = charges[5*y+z]
            if split_count == 3:
                cost += charges[5*z+x]+charges[5*x+y]
            assert lower + denominator*(minimum_shift+cost-ordinary) >= 0
        assert seen == expected
        print("Split axes", split_count, "boundary boxes and orders", len(seen), flush=True)


def verify():
    certificate = json.loads((HERE / "split-average-certificate.json").read_text())
    exponent = Fraction(certificate["exponent"])
    assert Fraction(3,2) < exponent < 2
    edges, local, routes, counts = scores(exponent)
    unit = power.UNIT
    shifts = certificate["bin_shift"]
    charges = certificate["charges"]
    assert len(shifts) == 6 and all(type(h) is int for h in shifts)
    assert len(charges) == 25 and all(type(v) is int and v >= 0 for v in charges)
    weighted = sum(c*h for c,h in zip(counts,shifts))
    changes = [(weighted-h*sum(counts))//sum(counts) for h in shifts]
    min_shift = 3*min(changes)
    # Add the mean-zero correction, rounded downward, when checking ordinary points.
    corrected = [[value+changes[i//len(routes)] for value in row] for i,row in enumerate(local)]
    lower, count = power.minimum(edges, corrected, routes)
    assert count == 139_207_960 and lower*unit == certificate["ordinary_units"]
    ordinary = int(lower*unit)
    print("Exponent", exponent, "ordinary triples", count, "score units", ordinary, flush=True)
    subdivisions = certificate["subdivisions"]
    assert type(subdivisions) is int and 1 <= subdivisions <= 32
    with tempfile.TemporaryDirectory() as work:
        tables = Path(work) / "scores.bin"
        with tables.open("wb") as output:
            assert array("q").itemsize == 8
            for matrix in (edges, local):
                for row in matrix:
                    array("q", row).tofile(output)
            output.write(bytes(int((y,z) in route) for y,z in product(range(6),repeat=2)
                               for route in routes))
        executable = Path(work) / "averages"
        subprocess.run([os.environ.get("CXX","c++"), "-O3", "-std=c++17",
                        str(HERE / "exact_split_averages.cpp"), "-o", str(executable)], check=True)
        split_boxes(executable, tables, charges, ordinary, min_shift, subdivisions)
    mass = power.atom_bound(exponent)
    cap = total_charge(charges, certificate["mark_dual"])
    gap = (ordinary-mass*cap)/unit
    print("Maximum point mass", mass, "integer mark charge", cap, "expectation margin", gap)
    assert gap > 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact verification")
    verify()
