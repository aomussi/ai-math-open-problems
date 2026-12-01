"""Check the two rational bounds in the appendix on the coefficient 364."""

from fractions import Fraction


def coefficients(s):
    assert 0 < s < Fraction(1, 2) and 1 - 4 * s + s**2 >= 0
    return 8 * (1 - s) / (1 - 2 * s), 2 / s - 1


def partial_sum(x, terms):
    return sum(x**j / (j + 1) for j in range(1, terms + 1))


def main():
    a, b = coefficients(Fraction(4, 15))
    first_bound = 2 * a * (2 * b + Fraction(5, 3))
    assert first_bound == Fraction(7744, 21) < 369

    v = Fraction(10864, 40545)
    assert 1 - 4 * v + v**2 == Fraction(1, 40545**2)
    a, _ = coefficients(v)
    x = 2 * v
    phi_upper = partial_sum(x, 55) + x**56 / (57 * (1 - x))
    phi_lower = partial_sum(v / 2, 19)
    ratio_upper = Fraction(16, 3) + (2 * a + Fraction(8, 3) * phi_upper) / phi_lower
    assert ratio_upper < Fraction(363689548, 10**6) < 364

    print(f"First bound: {first_bound} < 369")
    print("Refined bound: H(n1,n2,n3) / M(n1,n2,n3) < 363.689548 < 364")


if __name__ == "__main__":
    main()
