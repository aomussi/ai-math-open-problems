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

Write $M(\mathbf n)$ for the largest 2-comparable set in the box with
side lengths $\mathbf n$, and $H(\mathbf n)$ for the largest tournament
order under the three path caps $\mathbf n$. The current comparison uses
a theorem for arbitrary finite digraphs.

| Declaration | Statement |
| --- | --- |
| [Green88.DirectedPath.retain_unscaled_intervals](Green88/IntervalPartition.lean) | If every simple path has at most $L$ vertices, at least one quarter of the vertices admit a block interval assignment in the original $L$ positions. |
| [constant_rectangular_cap_four](Green88/ConstantComparisonFour.lean) | A tournament under caps $\mathbf n$ has at most $4M(\mathbf n)$ vertices. |
| [rectangular_constant_comparison_four](Green88/ConstantComparisonFour.lean) | $M(\mathbf n)\le H(\mathbf n)\le 4M(\mathbf n)$ for separate caps. |
| [finite_size_constant_comparison_four](Green88/ConstantComparisonFour.lean) | $G(n)\le H(n)\le 4G(n)$ for every $n$. |
| [rectangular_path_endpoint_four](Green88/ConstantComparisonFour.lean) | $\lvert T\rvert\le4(L_0L_1L_2)^{\rho_3/3}$ with the actual longest path lengths. |
| [path_lower_bound_four](Green88/ConstantComparisonFour.lean) | $g(m)\ge(m/4)^{1/\rho_3}$ at every order. |

The five comparison declarations are in `Green88.ColoredTournament`.
The interval assignment uses half-open intervals $[a,b)$ of integer
coordinates, so adding one to the coordinates gives the manuscript's
convention. [DepthFirst.lean](Green88/DepthFirst.lean) cuts off a batch
using a source component's depth-first search. The retained vertices have
long enough entry-to-exit paths through the batch. [IntervalPartition.lean](Green88/IntervalPartition.lean)
concatenates these with entry paths that meet the unprocessed set only at
their endpoint. [IntervalEmbedding.lean](Green88/IntervalEmbedding.lean)
then embeds the retained tournament under the original caps.

The earlier comparison with coefficient $364$ is also available.

| Declaration | Statement |
| --- | --- |
| [rectangular_constant_comparison_364](Green88/ConstantComparison364.lean) | $M(\mathbf n)\le H(\mathbf n)\le 364\,M(\mathbf n)$ for separate caps. |
| [finite_size_constant_comparison_364](Green88/ConstantComparison364.lean) | $G(n)\le H(n)\le 364\,G(n)$ for every $n$. |
| [constant_rectangular_cap_364](Green88/ConstantComparison364.lean) | A tournament under caps $\mathbf n$ has at most $364\,M(\mathbf n)$ vertices. |
| [rectangular_path_endpoint_364](Green88/ConstantComparison364.lean) | $\lvert T\rvert\le364(L_0L_1L_2)^{\rho_3/3}$ with the actual longest path lengths. |
| [path_lower_bound_364](Green88/ConstantComparison364.lean) | $g(m)\ge(m/364)^{1/\rho_3}$ at every order. |

The proof uses [pack_disjoint_paths](Green88/VariablePathPacking.lean)
for paths of arbitrary individual lengths. The sweep counts the deleted
paths with weights on a finite set of scales. The harmonic sum bound
follows by induction from diagonal concatenation of grid boxes.
[ScaleWeightCertificate.lean](Green88/ScaleWeightCertificate.lean)
checks the bounds for 2048 subdivisions using integer divisions, with
the lower and upper sums rounded in opposite directions.

The earlier comparison with coefficient $11{,}400$ is also available.

| Declaration | Statement |
| --- | --- |
| [`rectangular_constant_comparison`](Green88/ConstantComparison.lean) | $M(\mathbf n)\le H(\mathbf n)\le 11400\,M(\mathbf n)$ for separate caps. |
| [`finite_size_constant_comparison`](Green88/ConstantComparison.lean) | $G(n)\le H(n)\le 11400\,G(n)$ for every $n$. |
| [`constant_rectangular_cap`](Green88/ConstantComparison.lean) | A tournament under caps $\mathbf n$ has at most $11400\,M(\mathbf n)$ vertices. |
| [`rectangular_path_endpoint_11400`](Green88/ConstantComparison.lean) | $\lvert T\rvert\le 11400(L_0L_1L_2)^{\rho_3/3}$ with the actual longest path lengths. |
| [`path_lower_bound_11400`](Green88/ConstantComparison.lean) | $g(m)\ge(m/11400)^{1/\rho_3}$ at every order. |

The proof with coefficient $11{,}400$ schedules a vertex-disjoint family of paths of a common length.
It uses one-sided wait counts, the three-row splice, and the existing
interval embedding to bound the number of removed vertices. The greedily
reduced boxes fit in 95 copies of the starting box by concatenating along
two axes. The common-length instance of the packing lemma suffices because
each deletion round takes paths of exactly the cutoff length.

The earlier comparisons and exponent statements are also available.

| Theorem in `Green88.ColoredTournament` | Statement |
| --- | --- |
| [`finite_size_comparison`](Green88/FiniteComparison.lean) | For every $n\ge1$, $G(n)\le H(n)\le C\log(2n)G(n)$, with $C=1400$ as a witness. |
| [`reciprocal_exponents`](Green88/ReciprocalExponents.lean) | The limits of $\log G(n)/\log n$ and $\log g(m)/\log m$ are $\rho_3$ and $1/\rho_3$, where $\rho_3=\sup_{n\ge2}\log G(n)/\log n$. |
| [`optimal_power_exponent`](Green88/ReciprocalExponents.lean) | The supremum of exponents $b$ admitting one constant $c>0$ with $g(m)\ge c m^b$ at every positive order is $1/\rho_3$. |
| [`path_lower_bound_with_log`](Green88/PathEndpoint.lean) | Some constant $c>0$ satisfies $g(m)\ge c m^{1/\rho_3}/(\log(2m))^{1/3}$ for every $m\ge1$. |
| [`rectangular_path_cap`](Green88/RectangularEndpoint.lean) | There is an absolute $C$ such that a tournament of order $m$ with three path caps $n_i$ satisfies $m\le C(n_0n_1n_2)^{\rho_3/3}$. |
| [`rectangular_path_endpoint`](Green88/RectangularEndpoint.lean) | The power bound with the exact longest path lengths $L_i$ and an unspecified absolute constant. |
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

The toolchain and manifest pin Lean 4.35.0 and Mathlib v4.35.0. The
commands below use Elan and Git.

### Build from source

Run the following command from this Lean project directory, which is
`results/green-problem-88/lean` in the repository and `supplement/lean`
in the manuscript source archive.

```sh
lake build Green88
```

Lean elaborates the Green88 sources and checks their declarations during
the build. The [Mathlib cache](#optional-mathlib-cache) supplies prebuilt
dependency modules for this step.

### Audit axiom dependencies

From the same directory, run

```sh
lake env lean --trust=0 --stdin <<'LEAN'
import Green88

#print axioms Green88.green_88
#print axioms Green88.rectangular_moments
#print axioms Green88.rectangular_exponent
#print axioms Green88.DirectedPath.retain_unscaled_intervals
#print axioms Green88.ColoredTournament.constant_rectangular_cap_four
#print axioms Green88.ColoredTournament.rectangular_constant_comparison_four
#print axioms Green88.ColoredTournament.finite_size_constant_comparison_four
#print axioms Green88.ColoredTournament.rectangular_path_endpoint_four
#print axioms Green88.ColoredTournament.path_lower_bound_four
#print axioms Green88.ColoredTournament.finite_size_comparison
#print axioms Green88.ColoredTournament.reciprocal_exponents
#print axioms Green88.ColoredTournament.optimal_power_exponent
#print axioms Green88.ColoredTournament.path_lower_bound_with_log
#print axioms Green88.ColoredTournament.rectangular_path_cap
#print axioms Green88.ColoredTournament.rectangular_path_endpoint
#print axioms Green88.ColoredTournament.path_lower_bound_at_optimal_exponent
#print axioms Green88.ColoredTournament.pack_uniform_paths
#print axioms Green88.ColoredTournament.constant_rectangular_cap
#print axioms Green88.ColoredTournament.rectangular_constant_comparison
#print axioms Green88.ColoredTournament.finite_size_constant_comparison
#print axioms Green88.ColoredTournament.rectangular_path_endpoint_11400
#print axioms Green88.ColoredTournament.path_lower_bound_11400
#print axioms Green88.ColoredTournament.pack_disjoint_paths
#print axioms Green88.ColoredTournament.constant_rectangular_cap_364
#print axioms Green88.ColoredTournament.rectangular_constant_comparison_364
#print axioms Green88.ColoredTournament.finite_size_constant_comparison_364
#print axioms Green88.ColoredTournament.rectangular_path_endpoint_364
#print axioms Green88.ColoredTournament.path_lower_bound_364
LEAN
```

The command loads the built modules and reports each declaration's
transitive axiom dependencies. The declarations report
`[propext, Classical.choice, Quot.sound]`.

The grid, modular, higher-dimensional, and color-avoidance
modules contain their own `#print axioms` commands. The build reports
the same three axioms for those theorems. The grid proof uses Mathlib's
triangle removal lemma to derive the qualitative upper bound.

### Replay the project declarations

After the build, run

```sh
lake env lean --trust=0 ReplayProject.lean
```

[ReplayProject.lean](ReplayProject.lean) reads the saved Green88 declarations
and uses Lean's `Kernel.Environment.replay` to re-add the safe, nonpartial
declarations in dependency order. It starts with an environment containing
the built external modules, including Lean and Mathlib. The script checks that all
target declarations are recovered in the replayed environment.

```text
Replaying 1831 safe, nonpartial declarations in 71 Green88 modules.
PASS: recovered all 31 target declarations in the replayed environment.
```

### Optional Mathlib cache

A first build can use prebuilt Mathlib artifacts. Run the following
before `lake build Green88` to download the required portion of the cache.

```sh
awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib[.]/ {print $3}' \
  Green88/*.lean | sort -u | xargs lake exe cache get
```

## Reading the proof

The proof with coefficient $364$ uses the [row clock for unequal
lengths](Green88/VariablePathClock.lean). The count of [matches within each
row](Green88/MatchingDeficit.lean) charges unmatched slots to the waits.
The [packing proof](Green88/MatchedPacking.lean) uses the three-row splice
and interval embedding to bound the number of matched pairs. The
[two-color sweep](Green88/PathSweep.lean) supplies the remaining caps,
and [the finite weight bounds](Green88/ScaleWeights.lean) allocate the
weight of each path across different caps.

The proof with coefficient $11{,}400$ starts with the placement rule in
[PathClock.lean](Green88/PathClock.lean). [IntervalCounts.lean](Green88/IntervalCounts.lean)
counts the failing endpoints and gives the row cut that retains one quarter
of the early candidates. [RowComponents.lean](Green88/RowComponents.lean),
[PathSplice.lean](Green88/PathSplice.lean), and [PathWindows.lean](Green88/PathWindows.lean)
prove the interval order and count the candidates.
[PathPacking.lean](Green88/PathPacking.lean) embeds those candidates.
[PathPruning.lean](Green88/PathPruning.lean) deletes a maximal path family and
[BoxConcatenation.lean](Green88/BoxConcatenation.lean) bounds the sum of the
reduced-box maxima. [ConstantComparison.lean](Green88/ConstantComparison.lean)
combines these estimates and proves the consequences at the optimal exponent.

| File | Contents |
| --- | --- |
| [Basic.lean](Green88/Basic.lean) | 2-comparability, injectivity of two-coordinate projections, strict chains in sections, and completion of triangles |
| [Qualitative.lean](Green88/Qualitative.lean) | The uniform $o(N^2)$ bound via triangle removal |
| [Rectangle.lean](Green88/Rectangle.lean) | Rank compression and bounds for rectangular boxes |
| [Coarse.lean](Green88/Coarse.lean) | Interval decomposition, projection counts, and groups of boxes on a coarse line |
| [Selection.lean](Green88/Selection.lean) | Transfer of comparability across one shared coarse coordinate and greedy selection |
| [Sampling.lean](Green88/Sampling.lean) | Exact finite counting of independent coordinate choices and marked boxes |
| [Budget.lean](Green88/Budget.lean) | Removal of groups on long lines and the arithmetic–geometric mean inequality for projection ratios |
| [Moments.lean](Green88/Moments.lean) | Fourth-moment bound on a coarse line and Hölder interpolation |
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

The grid theorem uses the two-moment argument in Section 2 of the
revised manuscript. [Induction.lean](Green88/Induction.lean) bounds the
moments of order $2/3$ and $6$ of the normalized box masses.
[Moments.lean](Green88/Moments.lean) gives the fourth-moment bound on
each line by telescoping and applies Hölder's inequality.
[Sampling.lean](Green88/Sampling.lean) uses finite double counting to
compute the expected total weight on the marked boxes.

Each axis uses blocks of width $\lfloor r/k\rfloor+1$, truncated at the
boundary. The sampling space includes padded offsets, which mark a box
only when they occur in its projections. The triangle removal lemma and
the lexicographic product argument complete the
[proof of the grid theorem](Green88/Theorem.lean).

## References

- Ben Green, [100 open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf), Problem 88.
- W. T. Gowers and J. Long, [The length of an $s$-increasing sequence of $r$-tuples](https://arxiv.org/abs/1609.08688).
- [Research note from the project release](https://github.com/aomussi/ai-math-open-problems/tree/v1.0.0/results/codex-084).
