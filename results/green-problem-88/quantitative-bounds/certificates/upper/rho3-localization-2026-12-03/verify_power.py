"""Integer verification of the six-bin conditional Hölder certificate."""

from fractions import Fraction
from functools import lru_cache
import gzip
from itertools import product
import json
from math import floor, lcm
from operator import add
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BASE = ROOT / "rho3-weak-paths-2026-12-03"
FORMS = ROOT / "rho3-strict-chains-2026-12-03"
sys.path.insert(0, str(FORMS))
sys.path.insert(0, str(ROOT / "rho3-transfer-2026-12-03"))
from verify_blocks import SCALE, power
from verify_quantile import check_matrices, dot, multiply_row, paths

Q = 6
UNIT = 10**14


def read_gzip(path):
    with gzip.open(path, "rt") as source:
        return json.load(source)


@lru_cache(None)
def bound(base, exp, upper):
    assert 0 <= base <= 1 and exp > 0
    if base in (0, 1):
        return base
    whole = floor(exp)
    fractional = exp - whole
    value = base**whole
    if fractional:
        value *= Fraction(power(base.numerator, base.denominator, fractional, upper), SCALE)
    return value


def geometry(routes):
    lookup = {frozenset(v): i for i, v in enumerate(routes)}
    reverse, transpose = [], []
    for b in range(Q):
        for route in routes:
            reverse.append((Q-1-b)*len(routes) + lookup[frozenset((Q-1-x,Q-1-y) for x,y in route)])
            transpose.append(b*len(routes) + lookup[frozenset((y,x) for x,y in route)])
    return reverse, transpose, [reverse[i] for i in transpose]


def gram_edges(d, weights, old, symmetries, length):
    forms = read_gzip(FORMS / "quantile-forms.json.gz")
    features = read_gzip(BASE / "path-features.json.gz")
    a, b = forms["diagonal"], forms["forward"]
    rows, scale = features["features"], features["feature_scale"]
    nb, dim = 5, 22
    assert forms["bin_features"] == nb and len(a) == len(b) == dim
    assert len(rows) == Q*length and all(len(row) == dim for row in a+b+rows)
    assert all(type(x) is int for row in a+b+rows for x in row)
    assert all(row[:nb] == rows[(i//length)*length][:nb] for i,row in enumerate(rows))
    assert check_matrices(a,b,nb) == (66,51)
    centers = [sum(w*rows[i*length][j] for i,w in enumerate(weights))/scale for j in range(nb)]
    centers += [Fraction(v, old["path_center_scale"]) for v in old["path_centers"]]
    den = lcm(scale, *(v.denominator for v in centers))
    shifts = [int(v*den) for v in centers]
    z = [[v*(den//scale)-s for v,s in zip(row,shifts)] for row in rows]
    assert all(sum(w*z[i*length][j] for i,w in enumerate(weights)) == 0 for j in range(nb))
    r = 3/d-1
    assert r >= Fraction(37,63)
    raw = []
    for u in z:
        forward = multiply_row(u,b)
        diagonal = r.numerator*dot(multiply_row(u,a),u)
        raw.append([2*r.denominator*dot(forward,v)-diagonal for v in z])
    reverse, transpose, both = symmetries
    divisor = 4*r.denominator*10**10*den**2
    # Round down only after adding the four symmetries in integer units.
    return [[((row[j]+raw[reverse[i]][reverse[j]]+raw[transpose[j]][transpose[i]]
                +raw[both[j]][both[i]])*UNIT)//divisor for j in range(len(rows))]
            for i,row in enumerate(raw)]


def local_scores(cert, weights, symmetries, length, d):
    n = Q*length
    raw = [[0]*(Q*Q) for _ in range(n)]
    common = [0]*n
    u = Fraction(3)/(3-d)
    scale, ts = cert["coefficient_scale"], cert["tangent_scale"]
    assert type(scale) is int and scale > 0 and type(ts) is int and ts > 0
    for mask1,mask2,k,values in cert["tests"]:
        assert all(type(i) is int and 0 < i < 1 << Q for i in (mask1,mask2))
        assert type(k) is int and k > 0 and len(values) == n
        jset = [i for i in range(Q) if mask1 & (1 << i)]
        kset = [i for i in range(Q) if mask2 & (1 << i)]
        columns = [j*Q+v for j in jset for v in kset]
        mass = sum(weights[i] for i in jset)*sum(weights[i] for i in kset)
        cap = bound(mass,u-1,True)
        # For observed outcome 0 the multiplier is nonpositive, for 1 it is nonnegative.
        table = {}
        for tnum in set(values):
            assert type(tnum) is int and 0 <= tnum <= ts
            t = Fraction(tnum,ts)
            low0 = floor(UNIT*(-(u-1)*t*bound(t,u-1,True)-cap))
            low1 = floor(UNIT*((u-(u-1)*t)*bound(t,u-1,False)-cap))
            table[tnum] = (low0,low1-low0)
        for i,tnum in enumerate(values):
            low, delta = table[tnum]
            common[i] += k*low
            increment = k*delta
            for column in columns:
                raw[i][column] += increment
    for i,row in enumerate(raw):
        for j in range(Q*Q):
            row[j] += common[i]
    h = [Fraction(int(i),scale) for i in cert["bin_terms"]]
    assert len(h) == Q
    mh = dot(h,weights)
    reverse, transpose, both = symmetries
    result = []
    for i,row in enumerate(raw):
        # Each of the 3 cyclic tests uses the same symmetrized table.
        offset = floor(UNIT*(mh-h[i//length]))
        result.append([offset+(row[y*Q+z]+raw[reverse[i]][(Q-1-y)*Q+Q-1-z]
                         +raw[transpose[i]][z*Q+y]+raw[both[i]][(Q-1-z)*Q+Q-1-y])//(12*scale)
                       for y,z in product(range(Q),repeat=2)])
    return result


def minimum(edges, local, routes, penalty=None):
    candidates = {}
    for y,z in product(range(Q),repeat=2):
        options = [(i,0) for i,p in enumerate(routes) if (y,z) in p]
        if penalty is not None:
            detours = ({(y-1,z),(y-1,z+1),(y,z+1)}, {(y,z-1),(y+1,z-1),(y+1,z)})
            options += [(i,penalty) for i,p in enumerate(routes)
                        if (y,z) not in p and any(three <= p for three in detours)]
        candidates[y,z] = options
    states = {}
    for x,y,z in product(range(Q),repeat=3):
        states[x,y,z] = [(i+x*len(routes), c+local[i+x*len(routes)][y*Q+z])
                         for i,c in candidates[y,z]]
    answer, count = None, 0
    for x,y,z in product(range(Q),repeat=3):
        first,second,third = states[x,y,z],states[y,z,x],states[z,x,y]
        count += len(first)*len(second)*len(third)
        middle = [[edges[j][k]+c for k,_ in third] for j,c in second]
        for i,ci in first:
            closing = [edges[k][i]+ck for k,ck in third]
            for (j,_),row in zip(second,middle):
                value = edges[i][j]+ci+min(map(add,row,closing))
                if answer is None or value < answer:
                    answer = value
    return Fraction(answer,UNIT), count


def atom_bound(d):
    t, r = 2-d, 3/d-1
    m = Fraction(1,429)
    assert bound(m,t,False) > (1+m)/2
    for finer in (Fraction(1,5000), Fraction(1,6000)):
        lo,hi = r/(1+r), Fraction(1)
        for _ in range(55):
            mid = (lo+hi)/2
            if (1+r)*mid**2-r*mid >= m:
                hi = mid
            else:
                lo = mid
        assert (1+r)*hi**2-r*hi >= m and bound(finer,t,False) > hi
        m = finer
    result = Fraction(3,40_000_000)
    assert bound(m,d,True) < result
    return result


def verify():
    cert = read_gzip(HERE / "power-certificate.json.gz")
    old = json.loads((BASE / "path-caps.json").read_text())
    weights = [Fraction(v,sum(old["bin_counts"])) for v in old["bin_counts"]]
    assert len(weights) == Q and min(weights)>Fraction(1,6000) and weights == weights[::-1]
    d = Fraction(cert["exponent"])
    assert Fraction(3,2) < d < 2
    routes = paths()
    assert len(routes) == 252
    symmetry = geometry(routes)
    edges = gram_edges(d, weights, old, symmetry, len(routes))
    local = local_scores(cert, weights, symmetry, len(routes), d)
    good, count = minimum(edges,local,routes)
    print("exponent",d,"matrix dimensions",(66,51),"tests",len(cert["tests"]),flush=True)
    print("admissible triples",count,"score at least",good,flush=True)
    assert count == 139_207_960 and good > 0
    penalty = Fraction(9,20_000)
    extended, count = minimum(edges,local,routes,floor(UNIT*penalty))
    gap = extended - penalty*Fraction(75,4)*atom_bound(d)
    print("triples including missed corners",count,"direct gap at least",gap,flush=True)
    assert count == 388_812_108 and gap > 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact checks.")
    verify()
