# Numerical certificates for Green’s Problem 88

## Cuboid construction certificates

These are the coordinate files and checker for the three cuboid
constructions in the revised Green 88 manuscript by Shuma Sato.

Let $G(n)$ be the largest size of a pairwise 2-comparable subset of
$[n]^3$ and let $\rho_3=\sup_{n\ge2}\log G(n)/\log n$. Each data file
describes open cuboids in the unit cube. For each pair, one cuboid
precedes the other on at least two axes in the same direction. If $v_B$
denotes the volume of $B$ and $\sum_B v_B^{a_*}=1$, discretization gives
$\rho_3\ge 3a_*$. The optimal color-avoiding path exponent in arbitrary
three-colored tournaments is $1/\rho_3$.
[Gowers and Long, Lemma 3.3](https://arxiv.org/html/1609.08688#S3.SS2) ·
[Constant-factor comparison](../README.md#general-three-colored-tournaments)

| Coordinates | Cuboid pairs checked | Certified bound on $\rho_3$ | Certified bound on $1/\rho_3$ |
| --- | ---: | --- | --- |
| [10 cuboids](boxes-10.json) | 45 | $>31/20$ | $<20/31$ |
| [43 cuboids](boxes-43.json) | 903 | $>1.558593$ | $<0.64160430222138$ |
| [1,882 cuboids](boxes-1882.json) | 1,770,021 | $>1.558737$ | $<0.64154488533629$ |

## Verification

From the root of a clone of this repository, run the following command
with Python 3.10 or later and assertions enabled.

```sh
python3 results/green-problem-88/certificate/verify_boxes.py
```

The [checker](verify_boxes.py) uses the Python standard library. It
checks every pair using integer comparisons and verifies that
$\sum_B v_B^a>1$ at the stated rational test exponents. For 10 cuboids
it compares integer powers at $a=31/60$. It also verifies the two integer
inequalities used in the manuscript to bound the exponent of the symmetric
five-cuboid family of Gowers and Long. For the larger families it bounds
each power from below using successive integer square roots and reports
the margin over one and the resulting exponent bounds.
[Gowers and Long, Section 3.3](https://arxiv.org/html/1609.08688#S3.SS3)

## Coordinate format

- `denominator` is the common scale. The elements of each list in
  `axis_widths` are positive integers that sum to that scale.
- On each axis, the boundary coordinates are zero and the successive
  partial sums of the widths divided by `denominator`.
- Each entry of `boxes` gives a pair of zero-based boundary indices for
  each of the three axes, in order. Two open intervals are ordered when
  the end of the first is at or before the start of the second.

## Numerical bound on the comparison coefficient

The [current Lean theorem](../lean/Green88/ConstantComparisonFour.lean)
gives the comparison with coefficient $4$. The [earlier Lean proof](../lean/Green88/ConstantComparison364.lean#L138)
gives coefficient $364$. For that earlier argument, the
[rational checker](verify_comparison.py) verifies the finite series bounds
giving coefficient $363.689548$. From the repository root, run with Python
3.10 or later and assertions enabled.

```sh
python3 results/green-problem-88/certificate/verify_comparison.py
```
