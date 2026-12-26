# Egyptian fractions and Erdős problem 287

These studies grew out of work on [Erdős problem 287](https://www.erdosproblems.com/287). If distinct integer denominators greater than one have reciprocals summing to one, must some consecutive denominators in increasing order differ by at least three?

[Research overview](research-287/) · [中文研究总结](research-287/README.zh-CN.md) · [Standalone Python certificate](research-287/certificate/) · [Descent and open questions](research-287/descent.md)

| Study | What it contributes | Materials |
| --- | --- | --- |
| R78 extension · Row 3290 | Lean verifies all maxima through $\lfloor 2e\cdot20049282206614643039^{127}\rfloor$, inclusive (2,453 digits). | [Proof and replay](erdos-287/R78-extension/) · [Lean theorem](erdos-287/R78-extension/up/Step3290.lean) · [Audit](erdos-287/R78-extension/up/Step3290.log) |
| R78 · Finite denominator bound | Lean verifies all maxima through $\lfloor 2e\cdot5481495030379787^{127}\rfloor$, inclusive. This number has 2,000 digits. | [Proof and reproduction](erdos-287/R78/) · [Lean theorem](erdos-287/R78/Erdos287/R78.lean) · [Verification](erdos-287/R78/verification/) |
| R72 · Finite denominator bound | Lean verifies every largest denominator through approximately $3.6234582814\times10^{1025}$. | [Result and reproduction](erdos-287/finite-bound/) · [Lean theorem](erdos-287/finite-bound/Erdos287/Extension.lean) · [Axiom audit](erdos-287/finite-bound/logs/reimport.log) |
| R61 · Sparse Egyptian fractions | A common set of denominators for an interval of target sums. The question arose while trying to repair a reciprocal sum after changing some denominators. | [Paper](Sparse-Egyptian-Fractions.pdf) · [Finite Lean proofs](finite-lean/) |
| R69–R71 · Denominator gaps | A working proof for sufficiently large maximum denominators. Lean checks the finite combinatorics and threshold calculations. The analytic estimates still need expert review. | [Paper](erdos-287/R71-delivery/manuscript/paper.pdf) · [Reproduction guide](erdos-287/R71-delivery/) · [Lean scope](erdos-287/R71-delivery/FORMAL-SCOPE.md) |

**Problem 287 remains unresolved by these results.** The interval between the verified finite range and the large-scale argument remains uncovered here. Each study documents its own assumptions and formal coverage.

## Sparse Egyptian fractions on a prescribed lattice

**DCYYSOFT** · Research preprint · 15 December 2026

[Read the paper (PDF)](Sparse-Egyptian-Fractions.pdf) · [LaTeX source](Sparse-Egyptian-Fractions.tex)

How few denominators can serve an entire interval of rational targets? The same set must work for every target, although each target may use a different subset.

Let $D=4M^{2/3}$ and let $\Lambda$ be the least common multiple of the positive integers up to $D$. Choose a nonempty set $H$ of integers in $[M/2,M]$ and put $h=\sum_{n\in H}1/n$. We require every multiple of $1/\Lambda$ in $[h/3,2h/3]$ to be a reciprocal subset sum of $H$.

The manuscript gives the following asymptotic for the minimum size, where $u>1$ satisfies $u^5=u+1$.

$$
\min |H| \sim \frac{4M^{2/3}}{\log(u+u^{-2})}.
$$

The paper also studies the distribution of near minimizers and shows how to impose parity and prime-power restrictions on the denominators and their neighbors while retaining the leading constant. The bounds on the remainder have different orders.

## Verification and scope

This is an AI-assisted preprint. OpenAI models contributed to mathematical development, drafting and internal checks. The manuscript has not undergone journal peer review.

[Finite lower bound in Lean 4.36.0](finite-lean/README.md) · [Theorem statements](finite-lean/R61.lean) · [Axiom audit](finite-lean/logs/axioms.txt)

Given central coverage, `finiteCertificate` and `logBound` bound the size of a finite set and retain a penalty for interior denominators. The proof does not require that each denominator divide the lattice parameter. The construction of covering sets, the sharp asymptotic, and the full stability theorem remain paper results. This work does not resolve Erdős problem 287.

## Build

The source includes its bibliography. With Tectonic 0.17.0 installed, run

```sh
tectonic --untrusted Sparse-Egyptian-Fractions.tex
```

The first build may fetch TeX resources. To verify the distributed files on macOS, run `shasum -a 256 -c SHA256SUMS` before rebuilding.
