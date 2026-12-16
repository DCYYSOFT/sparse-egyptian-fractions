# Why a correction of the reciprocal sum can fail

Assume a counterexample exists. Choose one minimizing successively its maximum $M$, cardinality, sum and sum of squares. Denote it by $A$, with least element $m$. Every two consecutive sites of $[m,M]$ meet $A$. Write $w(S)=\sum_{n\in S}1/n$.

## The exact bookkeeping

Set $D=4M^{2/3}$ and $\Lambda=\operatorname{lcm}(1,\ldots,\lfloor D\rfloor)$. The R61 construction supplies an even pool $H$ near the upper end, with $h=w(H)$. For sufficiently large $M$ a pool of asymptotically optimal size $(1.556461234\ldots+o(1))D$ represents every grid point $k/\Lambda$ in $[h/3,2h/3]$ as a reciprocal subsum. This statement concerns a pool whose sites can be freely selected.

Suppose $J\subseteq A\setminus H$ contains $M$. Discard $J$ and replace the remaining exterior by $B$, disjoint from $H$. Define

$$E=w(B)-w(A\setminus(H\cup J)).$$

Since $w(A)=1$, the exact amount needed from the pool is

$$1-w(B)=w(A\cap H)+w(J)-E.$$

If this quantity is a central grid point, choose a representing subset of $H$. For a sufficient spacing test require $B$ to contain both endpoints of a shorter interval containing $B\cup H$, every neighbor of a pool site inside that interval, and at least one member of each consecutive pair outside the pool. All pool choices then preserve spacing. This proves descent when the new maximum is strictly smaller. A forced pool bit, an unpaid neighbor or a denominator outside the grid can invalidate this application.

## One test for a genuine obstruction

For an odd prime $p$ and $M=2p^u$ with $u\ge1$, multiply the original equation by $p^u$ and reduce modulo $p$. Only $M$ and possibly $M/2$ survive. Thus $1/2$ or $1/2+1$ must vanish. The only possibility is $p=3$ and $M/2\in A$.

There is a concrete replacement worth testing before any modular search:

$$\frac1M+\frac1{M/2}=\frac1{5M/9}+\frac1{5M/6}.$$

For $9\mid M$ and $6\mid M$ these are integer sites. If both new sites are absent and both neighbors of $M/2$ are selected within the old interval, this replacement preserves the sum and spacing and lowers the maximum. The old tail simply ends at its last retained site. Consequently a minimum cannot have all these properties at once.

## What remains

Under additional common guard and occupancy hypotheses, the ternary calculation can be reduced to at most 13 upper digits. In the longest case $u\equiv1\pmod{12}$ and $.363<m/M<.368$, the possible first failed prefixes in the clean frozen configuration end at layers 5, 6, 8, 9 or 12. A failure means no choice of the entire prefix works, even after revisiting earlier choices. This index list is a scoped research result. Its technical proof is outside this short note.

For layer 5 the old ternary equation alone is compatible with all 50 projected cases. The missing step is to determine which repair sites can actually be freed on the same integer set. Arbitrarily declaring a neighbor absent can simulate a blockage without producing its required prime-power constraints. Two examples whose reciprocal sums bracket one also fail to supply an exact solution. Even a complete analysis of this family would leave other maxima and boundary conditions to treat.
