"""Rational renewal, deviation and collision estimates for the all-width constant."""

from fractions import Fraction as F
from itertools import accumulate
from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rho3-balanced-packing-2026-12-03"))
from verify_constants import exp_interval


BINS = 256
MASS = 10**14
BYTES = 16
LOOKAHEAD = 72
HALF_WINDOW = F(27, 16)


def encode(values):
    return int.from_bytes(b"".join(v.to_bytes(BYTES, "little") for v in values), "little")


def renewal_bound(cell_mass):
    """Lower expectation of exp(-25*|sum-r|/16) on a visit within 27/16 of r."""
    assert all(x >= 0 for x in cell_mass) and sum(cell_mass) <= MASS
    assert MASS*MASS < 1 << (8*BYTES) and BINS % 16 == 0
    horizon = int((LOOKAHEAD+HALF_WINDOW)*BINS)
    stride = encode(cell_mass)
    mask = (1 << (8*BYTES*(horizon+1)))-1
    law = MASS  # On the empty path only the constant coefficient is nonzero.
    first = (LOOKAHEAD-31)*BINS
    width = LOOKAHEAD*BINS-first+1
    bounds = [[0]*width for _ in range(27)]
    for k in range(1, int((LOOKAHEAD+HALF_WINDOW)//(2*HALF_WINDOW))+1):
        # In base 2^(8*BYTES), no coefficient of the product can cause a carry.
        data = ((law*stride) & mask).to_bytes(BYTES*(horizon+1), "little")
        masses = [int.from_bytes(data[j:j+BYTES], "little")//MASS
                  for j in range(0, len(data), BYTES)]
        assert sum(masses) <= MASS
        prefix = list(accumulate(masses, initial=0))
        law = encode(masses)
        for j, row in enumerate(bounds, 1):
            b = j*(BINS//16)
            if b <= k:
                continue
            for v in range(width):
                u = first+v
                row[v] += prefix[u+b-2*k]-prefix[u-b]
    z = F(9069, 10000)
    assert z*exp_interval(F(25, 256), 16)[1] < 1
    # Nested events, with the last shell carrying its full weight.
    weights = [z**j*(1-z if j < 27 else 1) for j in range(1, 28)]
    common = weights[-1].denominator*10000
    assert all(common % w.denominator == 0 for w in weights)
    weighted = [0]*width
    for row, fraction in zip(bounds, weights):
        weight = int(common*fraction)
        for v, value in enumerate(row):
            weighted[v] += weight*value
    return F(min(weighted), MASS*common)


def all_width_constant(delta):
    lam, beta = F(3, 1250), F(76, 10**9)
    assert F(806, 1000)**2 > F(649, 1000)
    c = F(815, 100)*beta + exp_interval(62*lam+31*beta, 16)[1]*(F(806, 1000)*lam+31*beta)**2/2
    assert c < F(2129, 10**6)*lam and 2*c < F(2335, 10**6)*lam
    assert 3*c < 14*F(813, 100)*beta
    w, radius = 2, 1776
    loss_exponent = lam*(radius-2*(LOOKAHEAD+HALF_WINDOW)-2*w)-31*beta
    weighted_mass = delta*(1-14/exp_interval(loss_exponent, 32)[0])
    assert weighted_mass > 0
    # On shell t the bump equals 1-exp(-lambda*w*(radius/w-t)).
    # The binomial lower bound 1-lambda*w and downward truncation suffice.
    unit = 10**16
    powers = [unit]
    for _ in range(radius//w):
        powers.append(int(powers[-1]*(1-lam*w)))
    size = F(0)
    for t in range(radius//w):
        f = 1-F(powers[radius//w-t], unit)
        size += (9*t if t else 1)*(f+f*f)/2
    assert size < 2_010_000
    # The sampling coefficient is (1-exp(-1))^3 > 1/4. The shape costs exp(-2*w).
    assert (1-1/exp_interval(F(1), 8)[0])**3 > F(1, 4)
    assert exp_interval(F(42-2*w), 100)[0]*weighted_mass**3 > 4*size**2
    # For log(n) < 3*LOOKAHEAD, use G(n) >= floor(sqrt(n))^3 >= n^(3/2)/8.
    assert 42-F(61, 1000)*3*LOOKAHEAD > 3 and exp_interval(F(3), 12)[0] > 8
    print("Weighted mass and upper bound on the sum of shape weights", float(weighted_mass), float(size))
    print("Uniform coefficient exp(-42) verified.", flush=True)
