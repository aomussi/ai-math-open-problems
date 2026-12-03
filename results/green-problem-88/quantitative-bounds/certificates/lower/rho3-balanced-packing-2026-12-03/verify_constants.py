"""Rational checks for the stopping and sampling constants, and a five-point example."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent / "rho3-transfer-2026-12-03"))
from verify_blocks import power, SCALE


def exp_interval(x, terms):
    x = F(x)
    assert 0 <= x < terms+2
    low = sum(x**j/factorial(j) for j in range(terms+1))
    rest = x**(terms+1)/factorial(terms+1)/(1-x/(terms+2))
    return low, low+rest


def five_point(a, b, d, upper):
    def weight(v):
        return power(v.numerator,v.denominator,d/3,upper)
    return 2*weight(a**3)+3*weight(a*a*b)


def main():
    lam, beta = F(1,500),F(1,20000000)
    assert F(807,1000)**2 > F(65,100)
    A = 80*lam+40*beta
    assert 9*beta + exp_interval(A,12)[1]*(lam*F(807,1000)+40*beta)**2/2 < F(2,10**6)
    cap = F(2,10**6)
    assert -lam*F(21,10000)+cap < 0 and -lam*F(23,10000)+2*cap < 0
    assert lam*F(26,10000)+cap <= 18*8*beta
    assert 18*exp_interval(40*beta,5)[1]/exp_interval(2500*lam,25)[0] < F(122,1000)
    assert 1-F(122,1000)-F(349,1000) == F(529,1000)
    assert (1-1/exp_interval(1,8)[0])**3 > F(1,4)
    assert max(13*F("1.561"),14*(3-F("1.560"))) + F(8,3) < 23
    assert exp_interval(39,100)[0]*F(529,1000)**3 > 4*7501**4
    assert five_point(F(2,5),F(1,5),F(3,2),False) > SCALE
    assert five_point(F(2,5),F(1,5),F("1.541"),True) < SCALE
    assert five_point(F(5,12),F(1,6),F("1.546"),False) > SCALE
    print("All-width coefficient exp(-62) and the five-point sampling example verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact checks.")
    main()
