# A power saving for pairwise 2-comparable triples

**Theorem (answering Green's Problem 88).** There is an absolute $\delta>0$ such that every pairwise 2-comparable set $S\subseteq[N]^3$ has $|S|\le N^{2-\delta}$. Two distinct triples are 2-comparable if the difference has at least two strictly positive or at least two strictly negative coordinates.

Write $M(r,s,t)$ for the maximum over $[r]\times[s]\times[t]$, and $G(n)=M(n,n,n)$. Gowers and Long's Proposition 1.10 gives $G(n)=o(n^2)$. Fixed-coordinate sections form strict chains in the other two coordinates. Each two-coordinate projection is injective. [Green, Problem 88](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=42) · [Gowers and Long, Proposition 1.10](https://arxiv.org/html/1609.08688#S1.SS2)

## Modular question and extensions

The maximum in Green's modular question is exactly $p^2$ for every odd
prime $p$. The [extension note](extensions.md) gives the construction and
upper bound, the same exponent saving in higher-dimensional grids, and
the exact correspondence with color-avoiding paths when deleting one
color leaves an acyclic digraph. It also gives consequences for line
occupancy, pod packings, and monotone partial matrices.

## General three-colored tournaments

Every three-colored tournament on $m$ vertices has a simple directed path
on at least $m^{1/2+\varepsilon}$ vertices using at most two colors, for
some absolute $\varepsilon>0$. The [general theorem](lean/Green88/GeneralColorAvoiding.lean)
and the [proof outline](extensions.md#general-three-colored-tournaments)
cover arbitrary tournaments, including those where all color deletions
have directed cycles.

Let $H(\mathbf n)$ be the largest order of a three-colored tournament
where deleting color $i$ leaves no simple directed path with more than
$n_i$ vertices. The Lean proof gives
$M(\mathbf n)\le H(\mathbf n)\le 4\,M(\mathbf n)$ for every triple
of positive caps. With equal caps this gives
$G(n)\le H(n)\le 4\,G(n)$. The optimal path exponent is
$1/\rho_3$, where $\rho_3=\sup_{n\ge2}\log G(n)/\log n$, and the guaranteed
path length satisfies $g(m)\ge(m/4)^{1/\rho_3}$ at every order.
[General digraph interval theorem](lean/Green88/IntervalPartition.lean) · [Lean 4 comparison theorems](lean/Green88/ConstantComparisonFour.lean) · [Verification instructions](lean/README.md#verification)

The [rational certificate](certificate/README.md#numerical-bound-on-the-comparison-coefficient)
checks the numerical inequalities used in the previous comparison proof to obtain
$H(\mathbf n)<363.689548\,M(\mathbf n)$ for positive caps.

## Cuboid construction certificates

The 10-, 43-, and 1,882-cuboid constructions give lower bounds on the grid
exponent $\rho_3$. The 1,882-cuboid construction gives $\rho_3>1.558737$
and hence $1/\rho_3<0.64154488533629$. The coordinate files and integer
checker reproduce the numerical bounds in the revised manuscript.
[Data and verification instructions](certificate/README.md#cuboid-construction-certificates)

## Entropy formula and quantitative bounds

The [verification materials for the second paper](quantitative-bounds/certificates/README.md) reproduce the certified bounds $1.56004835494<\rho_3\le1.885886385$ and the uniform lower estimate with coefficient $e^{-42}$.

## Lean 4 formalization

[Source and verification instructions](lean/README.md) accompany the
written proof. The theorem [`Green88.green_88`](lean/Green88/Theorem.lean)
proves the full power saving, including the qualitative bound from
Mathlib's triangle removal lemma, the rectangular induction, and
removal of the leading constant. The theorem
[`Green88.modular_exact`](lean/Green88/Modular.lean) proves the sharp
modular bound and its attainment for every positive odd modulus. The
project also checks the [higher-dimensional reduction and bound](lean/Green88/HigherDimension.lean)
and the [color-avoiding path equivalence and bounds](lean/Green88/ColorAvoiding.lean).
It pins Lean 4.35.0 and Mathlib v4.35.0.

## Rectangular induction

Fix a sufficiently large $k\ge4$ with $G(k)/k^2$ small, and choose $\theta$ so that $k^{2-3\theta}=2$. We prove $M(r,s,t)\le2(rst)^\theta$ by induction on $rst$. If $r\le s\le t$ and $r\le k$, then the two-coordinate projection gives $M(r,s,t)\le rs\le 2(rst)^\theta$.

Split each of the three axes into $k$ consecutive blocks. Let $V$ be the product of the three maximum block widths. For a box $e$, let $p_e$ be the product of its three projection sizes divided by $V$, and $m_e=|S_e|/(2V^\theta)$. Compressing the occupied coordinate values and applying induction gives $m_e\le p_e^\theta$, hence $m_e^2\le p_e$. For a fixed fine coordinate value, the other two coarse indices form a chain of at most $2k-1$ distinct pairs. Counting those visits along each axis and using the arithmetic–geometric mean inequality yields
$$
\sum_e m_e^{2/3}\le\sum_e p_e^{1/3}\le 2k^2.
$$

On an axis-parallel line, the union of any $j$ boxes has occupied projection product at most $jV$, strictly below the parent volume. For the $j$ largest masses this gives $j m_{(j)}\le j^\theta$, so the fourth-power sum along the line is at most $1+\int_1^\infty x^{-4/3}\,dx=4$.

Choose a representative independently from each block along each axis. Mark a box when every projection contains the corresponding representative, an event of probability at least $m_e^2$. Two marked boxes sharing one coarse index inherit two strict comparisons from points sharing its representative. If all three indices differ, two comparisons always agree in direction. A maximal family of marked boxes with no two on one axis-parallel line is thus 2-comparable and has at most $G(k)$ members. Every mark lies on a line through some selected box, so the marked fourth powers sum to at most $12G(k)$. Expectation yields $\sum_e m_e^6\le12G(k)$.

Hölder's inequality gives
$$
\sum_e m_e
\le (2k^2)^{15/16}(12G(k))^{1/16}
\le k^2/8
$$
for a sufficiently large fixed $k$, since $G(k)=o(k^2)$. The rounding bound $V\le8rst/k^3$ and $k^{2-3\theta}=2$ then give $|S|\le2(rst)^\theta$.

## Removing the leading constant

Take words of length $\ell$ over $S$, and encode each of their three coordinate words by its lexicographic rank in $[N]^\ell$. For two different words, their first differing symbol gives at least two strict comparisons in the same direction, which persist in the encoded coordinates. Thus $|S|^\ell\le G(N^\ell)\le 2N^{\ell(2-\delta)}$. Taking $\ell$th roots and sending $\ell$ to infinity proves the bound.

The input $G(n)=o(n^2)$ can also be obtained from triangle removal. In a tripartite graph with parts of size $n$, let each triple supply a triangle. They are edge-disjoint by injectivity of two-coordinate projections. An extra triangle with vertices $(a,b,c)$ would come from three distinct triples $(a',b,c),(a,b',c),(a,b,c')$. If $a'<a$, comparing the first two triples at fixed $c$ gives $b<b'$. Comparing the second and third triples at fixed $a$ then gives $c>c'$. In the first and third triples the second coordinate is $b$, so $c>c'$ forces $a'>a$, a contradiction. Reversing the inequalities excludes $a'>a$. Hence there are at most $n^2$ triangles altogether, and triangle removal requires $o(n^2)$ edge deletions. The supplied edge-disjoint triangles require at least $|S|$ deletions.
