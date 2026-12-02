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

Take $\eta=2^{-36}$, $L=2^{54}$ and choose a fixed $k\ge L$ so that $(3L/\eta)G(k)\le k^2/32$. Put $\delta=\log 2/\log k$ and $\theta=(2-\delta)/3$. Thus $1/2\le\theta<2/3$, $k^{2-3\theta}=2$,
$$
2\eta^{\theta-1/3}\le1/32,\qquad 2\eta^{-1/3}L^{\theta-1}\le1/32.
$$
We prove $M(r,s,t)\le 2(rst)^\theta$ by strong induction on $rst$. Coordinates can be replaced by their relative ranks, preserving all strict comparisons. If $r\le s\le t$ and $r\le k$, then $M\le rs$ and
$$rs/(rst)^\theta\le r^{1-\theta}s^{1-2\theta}\le r^{2-3\theta}\le2.$$

Otherwise divide each axis into $k$ consecutive intervals differing in length by at most one. Let $a,b,c$ be the maximum interval sizes and $V=abc$. For each box $e$, let $u_e,v_e,w_e$ be the numbers of coordinate values used there, divided by $a,b,c$ respectively, and put $p_e=u_ev_ew_e$. Induction gives $|S_e|\le 2V^\theta p_e^\theta$.

For a fixed first-coordinate value the occupied pairs of coarse indices for the other two coordinates form a nondecreasing sequence, with at most $2k-1$ distinct pairs. Thus $\sum_e u_e\le r(2k-1)/a\le2k^2$, and similarly for the other axes. In particular $\sum_e p_e^{1/3}\le2k^2$.

- Boxes with $p_e\le\eta$ contribute at most $2 V^\theta k^2(2\eta^{\theta-1/3})$.
- There are at most $2\eta^{-1/3}k^2$ boxes with $p_e>\eta$. While an axis-parallel coarse line contains at least $L$ such remaining boxes, remove a group of exactly $L$. The three projection sizes of the group's union have product at most $LV$, and strictly less than $rst$ since two coordinates are confined to a single interval. Consequently induction applies to the whole group. All groups contribute at most $2 V^\theta k^2(2\eta^{-1/3}L^{\theta-1})$.
- Let $R$ be the remaining heavy boxes. In each coarse interval on each axis independently choose one actual coordinate uniformly. Mark each box if all three chosen coordinates occur in its three projections. Its marking probability is at least $p_e>\eta$. When two marked boxes share precisely one coarse coordinate, there are points in the two boxes sharing the chosen actual coordinate. Their other two coordinates must be strictly ordered in the same direction, and their distinct coarse indices also have that order. Select marked boxes greedily, deleting those sharing two coarse coordinates with a selected box. Each step removes at most $3L$ boxes, because every coarse axis-parallel line now contains fewer than $L$. The selected boxes form a 2-comparable set in $[k]^3$. With one equal coordinate the preceding argument applies. With none, at least two comparisons agree. Therefore at most $3LG(k)$ boxes can be marked. Expectation gives $|R|\le 3LG(k)/\eta\le k^2/32$. This last part contributes at most $2V^\theta k^2/32$.

Each coefficient is at most $1/32$. Since $r,s,t>k$, we have $a=\lceil r/k\rceil\le2r/k$, and similarly for $b,c$. Thus $V\le8rst/k^3$. Using $8^\theta\le4$ and $k^{2-3\theta}=2$, the three contributions sum to at most $\tfrac34\cdot2(rst)^\theta$. This completes the induction.

## Removing the leading constant

Take words of length $\ell$ over $S$, and encode each of their three coordinate words by its lexicographic rank in $[N]^\ell$. For two different words, their first differing symbol gives at least two strict comparisons in the same direction, which persist in the encoded coordinates. Thus $|S|^\ell\le G(N^\ell)\le 2N^{\ell(2-\delta)}$. Taking $\ell$th roots and sending $\ell$ to infinity proves the bound.

The input $G(n)=o(n^2)$ can also be obtained from triangle removal. In a tripartite graph with parts of size $n$, let each triple supply a triangle. They are edge-disjoint by injectivity of two-coordinate projections. An extra triangle with vertices $(a,b,c)$ would come from three distinct triples $(a',b,c),(a,b',c),(a,b,c')$. If $a'<a$, comparing the first two triples at fixed $c$ gives $b<b'$. Comparing the second and third triples at fixed $a$ then gives $c>c'$. In the first and third triples the second coordinate is $b$, so $c>c'$ forces $a'>a$, a contradiction. Reversing the inequalities excludes $a'>a$. Hence there are at most $n^2$ triangles altogether, and triangle removal requires $o(n^2)$ edge deletions. The supplied edge-disjoint triangles require at least $|S|$ deletions.
