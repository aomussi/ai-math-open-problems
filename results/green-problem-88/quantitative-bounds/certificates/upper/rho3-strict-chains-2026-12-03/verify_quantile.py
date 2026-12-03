"""Verify the optimized six-bin bound for the 3-dimensional grid using integers."""
from fractions import Fraction
from gzip import open as open_gzip
from itertools import combinations, product
from math import lcm
from operator import add
from pathlib import Path
import json


ACTIVE = ((126, 252, 378), (755, 700, 1475), (630, 448, 378))
BINS = 6


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def multiply_row(x, matrix):
    return [dot(x, column) for column in zip(*matrix)]


def positive_definite(matrix):
    """Bareiss elimination computes every leading principal minor exactly."""
    m = [row.copy() for row in matrix]
    n = len(m)
    assert all(len(row) == n for row in m)
    assert all(m[i][j] == m[j][i] for i in range(n) for j in range(i))
    previous = 1
    for k in range(n):
        pivot = m[k][k]
        assert pivot > 0
        for i in range(k+1, n):
            for j in range(i, n):
                num = pivot*m[i][j] - m[i][k]*m[k][j]
                value, rem = divmod(num, previous)
                assert rem == 0
                m[j][i] = m[i][j] = value
        previous = pivot


def check_matrices(a, b, nbin):
    n = len(a)
    def matrix(forward, diagonal):
        rows = []
        for i, u in product(range(3), range(n)):
            row = []
            for j, v in product(range(3), range(n)):
                if i == j:
                    x = diagonal*a[u][v]
                elif (j-i) % 3 == 1:
                    x = forward*b[u][v]
                else:
                    x = forward*b[v][u]
                row.append(x)
            rows.append(row)
        return rows
    positive_definite(matrix(1, 1))
    d = matrix(-63, 37)
    use = [i for i in range(3*n) if i % n >= nbin]
    positive_definite([[d[i][j] for j in use] for i in use])
    return 3*n, len(use)


def solve_three(rows, targets):
    m = [[Fraction(v) for v in row+[target]] for row, target in zip(rows, targets)]
    for k in range(3):
        pivot = next(i for i in range(k, 3) if m[i][k])
        m[k], m[pivot] = m[pivot], m[k]
        m[k] = [v/m[k][k] for v in m[k]]
        for j in range(3):
            if j != k:
                coefficient = m[j][k]
                m[j] = [v-coefficient*w for v,w in zip(m[j], m[k])]
    return [row[-1] for row in m]


def paths():
    result = []
    for steps in combinations(range(2*BINS-2), BINS-1):
        x = y = 0
        cells = {(x, y)}
        for j in range(2*BINS-2):
            if j in steps:
                x += 1
            else:
                y += 1
            cells.add((x, y))
        result.append(cells)
    return result


def main():
    with open_gzip(Path(__file__).with_name('quantile-forms.json.gz'), 'rt') as f:
        c = json.load(f)
    a, b, f = c['diagonal'], c['forward'], c['features']
    nbin, n = c['bin_features'], len(a)
    regions = paths()
    size, s = len(regions), len(f)
    assert c['bins'] == BINS and (size, s, n, nbin) == (252, 1512, 22, 5)
    assert all(len(row) == n for row in a+b+f) and len(b) == n
    assert all(type(v) is int for row in a+b+f for v in row)
    assert all(row[:nbin] == f[(i//size)*size][:nbin] for i,row in enumerate(f))
    dims = check_matrices(a, b, nbin)
    means = [sum(col) for col in zip(*f)]
    phi = [[s*v-z for v,z in zip(row, means)] for row in f]
    diag = [dot(multiply_row(x, a), x) for x in phi]
    assert min(diag) > 0
    # Compare the original normalized score at 1.89 with the direct proof at 1.8899.
    direct_d = Fraction(18899, 10000)
    direct_r = 3/direct_d - 1
    normalized_max = Fraction(max(diag), (s*10**7)**2 * 10**10)
    original_bound = Fraction(91326343825282515372280335767,
                              196644962304000000000000000000000000)
    direct_margin = original_bound - 3*(direct_r-Fraction(37, 63))*normalized_max
    m0 = Fraction(1, 512)
    t = 2-direct_d
    assert m0**t.numerator > ((1+m0)/2)**t.denominator and 9*direct_d > 17
    assert normalized_max < Fraction(177, 100000) and direct_margin > Fraction(1, 10**8)
    edges = [[2*dot(vb, x) for x in phi] for vb in (multiply_row(z, b) for z in phi)]
    group = [min(i//size, BINS-1-i//size) for i in range(s)]
    rows, targets, counts = [], [], []
    for tri in ACTIVE:
        bins = [v//size for v in tri]
        assert all((bins[(i+1)%3], bins[(i+2)%3]) in regions[tri[i]%size] for i in range(3))
        h = [sum(group[t] == j for t in tri) for j in range(3)]
        counts.append(h)
        rows.append([sum(diag[t] for t in tri), h[0]-h[2], h[1]-h[2]])
        targets.append(sum(edges[t][tri[(i+1)%3]] for i,t in enumerate(tri)))
    assert [u+v for u,v in zip(counts[0], counts[1])] == [2, 2, 2]
    r, h0, h1 = solve_three(rows, targets)
    assert r > Fraction(37, 63)
    offsets = (h0, h1, -h0-h1)
    den = lcm(*(x.denominator for x in (r, *offsets)))
    rnum = int(den*r)
    for i, row in enumerate(edges):
        penalty = rnum*diag[i] + int(den*offsets[group[i]])
        edges[i] = [den*v-penalty for v in row]
    for tri in ACTIVE:
        assert sum(edges[v][tri[(i+1)%3]] for i,v in enumerate(tri)) == 0
    available = {(x,y,z): [x*size+i for i,path in enumerate(regions) if (y,z) in path]
                 for x,y,z in product(range(BINS), repeat=3)}
    minimum, count = None, 0
    for x,y,z in product(range(BINS), repeat=3):
        first, second, third = available[x,y,z], available[y,z,x], available[z,x,y]
        count += len(first)*len(second)*len(third)
        second_edges = [[edges[j][k] for k in third] for j in second]
        for i in first:
            closing = [edges[k][i] for k in third]
            for j, middle in zip(second, second_edges):
                candidate = edges[i][j] + min(map(add, middle, closing))
                minimum = candidate if minimum is None else min(minimum, candidate)
    assert minimum == 0 and count == 139_207_960
    d = 3/(1+r)
    assert Fraction('1.88936459961695') < d < Fraction('1.88936459961696')
    print('matrix dimensions', dims, 'admissible triples', count, 'minimum score', minimum)
    print('direct score margin at 1.8899 exceeds 1e-8')
    print('r =', r)
    print('d =', d, 'between 1.88936459961695 and 1.88936459961696')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable exact checks.')
    main()
