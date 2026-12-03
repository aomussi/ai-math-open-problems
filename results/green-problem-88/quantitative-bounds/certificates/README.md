# Verification of the bounds for 2-comparable triples

This bundle accompanies Shuma Sato's *Monotone Sections and an Entropy Formula for 2-Comparable Triples*. The `upper/` and `lower/` directories contain the rational inputs and checkers for the quantitative bounds.

Run the commands from the directory containing `certificates/`. In a Git checkout this is `results/green-problem-88/quantitative-bounds/`.

## Requirements

Use Python 3.10 or later with assertions enabled. The upper certificate also needs a C++17 compiler available as `c++` or as the command named by `CXX`. The second enumeration receives its integer tables over standard input. The lower checker uses the Python standard library and streams through more than 4.7 million products.

## Weighted upper bound

```sh
python3 -B certificates/upper/rho3-induced-tables-2026-12-03/verify_upper.py
```

The checker verifies positive definiteness of the two matrices and reconstructs the rounded score tables. The Python and C++ enumerations return the same minimum and count.

```text
Exponent, pair tests, opposite-mean tests 377177277/200000000 2 6
Lower-rounded score in units of 1e-14, path triples 861 139207960
```

## Construction and uniform lower bound

```sh
python3 -B certificates/lower/rho3-induced-tables-2026-12-03/verify_lower.py
```

The checker reconstructs the ordered products and their positive axis masses from the compressed template and insertion records. It checks the root enclosure by outward rounding, encloses the logarithmic moments, bounds the renewal probability uniformly, and checks the coefficient `exp(-42)`. The final statements report the refined bracket for the critical exponent of the construction.

## Input integrity

```sh
shasum -a 256 -c certificates/SHA256SUMS
```

The manifest covers the source and data files in the two certificate directories. The [upper replay](upper-verification.txt) and [lower replay](lower-verification.txt) record the arithmetic checks. The certificate checkers use the stored rational inputs directly.
