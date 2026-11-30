# Green’s Problem 88 in Lean 4

The theorem `Green88.green_88` proves that there is a real constant
$\delta>0$ such that every pairwise 2-comparable set
$S\subseteq [N]^3$ satisfies $|S|\le N^{2-\delta}$.

In the Lean statement, `Fin N` indexes the $N$ coordinate values, and
`Green88.Comparable` means that two distinct coordinates strictly increase
in the same direction. This is the relation used in the problem statement
and in the Formal Conjectures entry.

The modular theorem `Green88.modular_prime_exact` gives the exact maximum
$p^2$ for each odd prime $p$, under Green's forbidden difference condition
in $\mathbb F_p^3$. The theorem `Green88.modular_exact` holds for every
positive odd modulus. Each theorem includes the upper bound and an
attaining set of size $p^2$. The [companion note](../extensions.md) gives
the mathematical proofs and their relation to the original problem.

The project also formalizes these extensions.

| Theorem | Statement |
| --- | --- |
| [`Green88.rectangular_exponent`](Green88/Theorem.lean) | A comparable set in a box of volume $V$ has size at most $V^\theta$ for a uniform $\theta<2/3$. |
| [`Green88.higher_dimensional_reduction`](Green88/HigherDimension.lean) | Any bound $C$ for comparable triples gives the bound $N^{q-r-1}C$ for $r$-comparable sets in $[N]^q$ when $2\le r<q$. |
| [`Green88.higher_dimensional_power`](Green88/HigherDimension.lean) | The same exponent saving gives $N^{q-r+1-\delta}$ for those parameters. |
| [`Green88.ColoredTournament.grid_equivalence`](Green88/ColorAvoiding.lean) | When one color deletion is acyclic, the feasible tournament orders for three path caps agree exactly with the feasible sizes of comparable sets in the corresponding box. |
| [`Green88.ColoredTournament.rectangular_path_power`](Green88/ColorAvoiding.lean) | In this class, a tournament on $m$ vertices with longest path lengths $L_i$ in the three color deletions satisfies $m\le (L_0L_1L_2)^\theta$. |
| [`Green88.ColoredTournament.color_avoiding_power`](Green88/ColorAvoiding.lean) | In the same class, $\max_i L_i\ge m^{1/(2-\delta)}$. |
| [`Green88.ColoredTournament.partition_path_power`](Green88/ColorAvoiding.lean) | If one color deletion admits a partition into $b$ induced acyclic parts, $m\le b(\max_i L_i)^{2-\delta}$. |
| [`Green88.ColoredTournament.general_path_bound`](Green88/GeneralColorAvoiding.lean) | For some absolute $\gamma>0$ every three-colored tournament satisfies $m\le 3000(\max_i L_i)^{2-\gamma}$. |
| [`Green88.ColoredTournament.general_color_avoiding_power`](Green88/GeneralColorAvoiding.lean) | For some absolute $\varepsilon>0$ every three-colored tournament of order $m\ge1$ has a simple directed path on at least $m^{1/2+\varepsilon}$ vertices avoiding one color. |

The results below also apply to arbitrary three-colored tournaments.

## Finite comparison and optimal exponent

Write $G(n)$ for [`gridMaximum n`](Green88/ExtremalFunctions.lean), the
largest pairwise 2-comparable subset of the cube of side length $n$.
Write $H(n)$ for `tournamentMaximum n`, the largest order for which all
three color deletions have longest simple path length at most $n$. Write
$g(m)$ for `guaranteedPath m`, the least possible maximum of the three
longest path lengths among tournaments on $m$ vertices. The theorem
`guaranteedPath_le_iff_le_tournamentMaximum` proves the inverse relation
$g(m)\le n \iff m\le H(n)$.

| Theorem in `Green88.ColoredTournament` | Statement |
| --- | --- |
| [`finite_size_comparison`](Green88/FiniteComparison.lean) | For every $n\ge1$, $G(n)\le H(n)\le C\log(2n)G(n)$, with $C=1400$ as a witness. |
| [`reciprocal_exponents`](Green88/ReciprocalExponents.lean) | The limits of $\log G(n)/\log n$ and $\log g(m)/\log m$ are $\rho_3$ and $1/\rho_3$, where $\rho_3=\sup_{n\ge2}\log G(n)/\log n$. |
| [`optimal_power_exponent`](Green88/ReciprocalExponents.lean) | The supremum of exponents $b$ admitting one constant $c>0$ with $g(m)\ge c m^b$ at every positive order is $1/\rho_3$. |
| [`path_lower_bound_with_log`](Green88/PathEndpoint.lean) | Some constant $c>0$ satisfies $g(m)\ge c m^{1/\rho_3}/(\log(2m))^{1/3}$ for every $m\ge1$. |
| [`rectangular_path_cap`](Green88/RectangularEndpoint.lean) | There is an absolute $C$ such that a tournament of order $m$ with three path caps $n_i$ satisfies $m\le C(n_0n_1n_2)^{\rho_3/3}$. |
| [`rectangular_path_endpoint`](Green88/RectangularEndpoint.lean) | The same bound with the exact longest path lengths $L_i$, as in Theorem 3 of the provisional manuscript. |
| [`path_lower_bound_at_optimal_exponent`](Green88/RectangularEndpoint.lean) | One constant $c>0$ gives $g(m)\ge c m^{1/\rho_3}$ for every $m\ge1$. |

The logarithmic comparison constructs a 2-comparable embedding of at least three quarters
of the vertices in a box with sides $AL_0,L_1,L_2$, where
$A=\lceil512\log(2m)\rceil$ and $L_i$ are the three path caps. The interval
recursion uses a depth-first search from a vertex maximizing the starting
allowance. When the search exhausts its reachable vertices before meeting
the target count, it supplies an ordered cut with zero loss. Cutting the
enlarged side into slabs gives the finite comparison. Taking three
lexicographic products with cyclically permuted coordinates gives the cube
root in the logarithmic bound. The grid result gives
[`1 ≤ gridExponent` and `gridExponent < 2`](Green88/GridExponent.lean).

For the rectangular endpoint, the interval recursion keeps blocks at the
original first-coordinate scale, with widths bounded below by a constant
times the block size to the power $1-1/10000$. Within a size range the
proof uses either a large planar matching or equal-sized chunks in rows
or columns. Independent offset choices in consecutive coordinate buckets
give a finite counting argument. The resulting estimates sum
geometrically, using the explicit $28$-point grid witness to bound
$\rho_3$ away from $3/2$.

Paths are simple and their lengths count vertices. The three colors are
indexed by `Fin 3`. The rectangular bounds use zero-based coordinates with
the same number of values on each axis as the written proof.

## Verification

The toolchain and manifest pin Lean 4.19.0 and Mathlib v4.19.0. The
commands below use Elan and Git.

### Build from source

From a fresh checkout of the repository, run

```sh
cd results/green-problem-88/lean
lake build Green88
```

Lean elaborates the Green88 sources and checks their declarations during
the build. The [Mathlib cache](#optional-mathlib-cache) supplies prebuilt
dependency modules for this step.

### Audit axiom dependencies

From the same directory, run

```sh
lake env lean --stdin <<'LEAN'
import Green88

#print axioms Green88.ColoredTournament.finite_size_comparison
#print axioms Green88.ColoredTournament.reciprocal_exponents
#print axioms Green88.ColoredTournament.optimal_power_exponent
#print axioms Green88.ColoredTournament.path_lower_bound_with_log
#print axioms Green88.ColoredTournament.rectangular_path_cap
#print axioms Green88.ColoredTournament.rectangular_path_endpoint
#print axioms Green88.ColoredTournament.path_lower_bound_at_optimal_exponent
LEAN
```

The command loads the built modules and reports each declaration's
transitive axiom dependencies. Each of the seven declarations reports
`[propext, Classical.choice, Quot.sound]`.

The earlier grid, modular, higher-dimensional, and color-avoidance
modules contain their own `#print axioms` commands. The build reports
the same three axioms for those theorems. The grid proof uses Mathlib's
triangle removal lemma to derive the qualitative upper bound.

### Replay the project declarations

After the build, run

```sh
lake env lean --trust=0 ReplayProject.lean
```

[ReplayProject.lean](ReplayProject.lean) reads the saved Green88 declarations
and uses Lean's `Environment.replay` to re-add the safe, nonpartial
declarations in dependency order. It starts with an environment containing
the built external modules, including Lean and Mathlib. The script checks that the
seven target declarations are recovered in the replayed environment.

```text
Replaying 737 safe, nonpartial declarations in 38 Green88 modules.
PASS: recovered all 7 target declarations in the replayed environment.
```

### Optional Mathlib cache

A first build can use prebuilt Mathlib artifacts. Run the following
before `lake build Green88` to download the required portion of the cache.

```sh
lake exe cache get \
  Mathlib.Combinatorics.SimpleGraph.Triangle.Removal \
  Mathlib.Analysis.MeanInequalities \
  Mathlib.Tactic.FinCases Mathlib.Tactic.Ring Mathlib.Tactic.Linarith \
  Mathlib.Tactic.FieldSimp Mathlib.Order.Interval.Finset.Nat \
  Mathlib.Data.Nat.Prime.Basic Mathlib.Data.ZMod.Basic \
  Mathlib.Data.Fintype.Order Mathlib.Data.Fin.VecNotation \
  Mathlib.Data.List.Chain Mathlib.Data.Fintype.Option Mathlib.Data.Nat.Log \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics \
  Mathlib.Analysis.SpecificLimits.Basic Mathlib.Data.Prod.Lex \
  Mathlib.Algebra.BigOperators.Group.Finset.Sigma
```

If the native cache executable fails to launch on macOS, use Lake's
Lean interpreter with the same cache arguments.

```sh
lake build cache
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get \
  Mathlib.Combinatorics.SimpleGraph.Triangle.Removal \
  Mathlib.Analysis.MeanInequalities \
  Mathlib.Tactic.FinCases Mathlib.Tactic.Ring Mathlib.Tactic.Linarith \
  Mathlib.Tactic.FieldSimp Mathlib.Order.Interval.Finset.Nat \
  Mathlib.Data.Nat.Prime.Basic Mathlib.Data.ZMod.Basic \
  Mathlib.Data.Fintype.Order Mathlib.Data.Fin.VecNotation \
  Mathlib.Data.List.Chain Mathlib.Data.Fintype.Option Mathlib.Data.Nat.Log \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics \
  Mathlib.Analysis.SpecificLimits.Basic Mathlib.Data.Prod.Lex \
  Mathlib.Algebra.BigOperators.Group.Finset.Sigma
```

## Reading the proof

| File | Contents |
| --- | --- |
| [Basic.lean](Green88/Basic.lean) | 2-comparability, injectivity of two-coordinate projections, strict chains in sections, and completion of triangles |
| [Qualitative.lean](Green88/Qualitative.lean) | The uniform $o(N^2)$ bound via triangle removal |
| [Rectangle.lean](Green88/Rectangle.lean) | Rank compression and bounds for rectangular boxes |
| [Coarse.lean](Green88/Coarse.lean) | Interval decomposition, projection counts, and groups of boxes on a coarse line |
| [Selection.lean](Green88/Selection.lean) | Transfer of comparability across one shared coarse coordinate and greedy selection |
| [Sampling.lean](Green88/Sampling.lean) | Exact finite counting of independent coordinate choices and marked boxes |
| [Budget.lean](Green88/Budget.lean) | Removal of groups on long lines and the arithmetic–geometric mean inequality for projection ratios |
| [Power.lean](Green88/Power.lean), [Induction.lean](Green88/Induction.lean) | The numerical inequalities and strong induction on rectangular volume |
| [Tensor.lean](Green88/Tensor.lean) | Lexicographic products and removal of the factor 2 |
| [Theorem.lean](Green88/Theorem.lean) | The cubical and rectangular grid bounds |
| [HigherDimension.lean](Green88/HigherDimension.lean) | Fixed-coordinate fibers and projection onto three coordinates |
| [DirectedPaths.lean](Green88/DirectedPaths.lean) | Longest simple paths, acyclic extensions, and directed Hamilton paths in tournaments |
| [ColorAvoiding.lean](Green88/ColorAvoiding.lean) | The height embedding, the converse grid construction, and the bounds with an acyclicity assumption |
| [DepthFirst.lean](Green88/DepthFirst.lean), [BlockCliques.lean](Green88/BlockCliques.lean) | Ordered blocks and the size bound for selected monochromatic sets |
| [TournamentGrid.lean](Green88/TournamentGrid.lean) | Heights for an arbitrary tournament and the bound on ordered incomparable pairs |
| [SparseGrid.lean](Green88/SparseGrid.lean), [GridCleaning.lean](Green88/GridCleaning.lean), [GridPower.lean](Green88/GridPower.lean) | Counting with coarse section chains, discarding defects, and deriving the power bound |
| [TournamentStrict.lean](Green88/TournamentStrict.lean), [GeneralColorAvoiding.lean](Green88/GeneralColorAvoiding.lean) | The strict square-root estimate at small orders and the unconditional path theorem |
| [PathBudget.lean](Green88/PathBudget.lean), [IntervalStretch.lean](Green88/IntervalStretch.lean) | Path allowances across ordered cuts, stretched intervals, and intervals at the original scale |
| [IntervalEmbedding.lean](Green88/IntervalEmbedding.lean), [FiniteComparison.lean](Green88/FiniteComparison.lean) | The interval-to-grid embedding and the finite comparison |
| [ExtremalFunctions.lean](Green88/ExtremalFunctions.lean), [GridExponent.lean](Green88/GridExponent.lean) | Extremal functions, lexicographic products and the optimal grid exponent |
| [ReciprocalExponents.lean](Green88/ReciprocalExponents.lean), [PathEndpoint.lean](Green88/PathEndpoint.lean) | Reciprocal limiting exponents and the bound with a cube-root logarithmic loss |
| [GridExponentWitness.lean](Green88/GridExponentWitness.lean), [EndpointSampling.lean](Green88/EndpointSampling.lean) | The exact 28-point witness and the finite sampling bound for blocks |
| [EndpointRows.lean](Green88/EndpointRows.lean), [EndpointPacking.lean](Green88/EndpointPacking.lean), [EndpointScales.lean](Green88/EndpointScales.lean) | Matching and cover alternatives, ordered chunks, and the sum over size ranges |
| [RectangularEndpoint.lean](Green88/RectangularEndpoint.lean) | The rectangular inequality and its log-free path consequence |
| [Modular.lean](Green88/Modular.lean) | The forbidden difference condition, injective projection, and attaining plane for the modular theorem |

The proof follows the manuscript's rectangular induction and tensor
argument. Each axis uses blocks of width $\lfloor r/k\rfloor+1$,
truncated at the boundary of the rectangle. The sampling space includes
the padded offsets in the last block. An offset marks a box only when it
occurs in the corresponding projection. Finite cardinality identities
therefore give the marking probabilities directly. The
arithmetic–geometric mean inequality bounds the sum of the cube roots
of the projection products.

## References

- Ben Green, [100 open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf), Problem 88.
- W. T. Gowers and J. Long, [The length of an $s$-increasing sequence of $r$-tuples](https://arxiv.org/abs/1609.08688).
- [Research note from the project release](https://github.com/aomussi/ai-math-open-problems/tree/v1.0.0/results/codex-084).
