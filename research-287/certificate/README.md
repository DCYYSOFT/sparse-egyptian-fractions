# Problem 287 — independent analytic attempt

**Status. Partial result.** I prove by a finite, deterministically checkable certificate that the assertion holds whenever the largest denominator N is at most

    B = 5(652524325 · 2^1068 + 1) − 1 > 10^331.

I do not prove the assertion for arbitrary N or construct a counterexample.

## The interval obstruction

Suppose that all gaps are at most two. Write m for the first denominator. If x is a positive integer with 5x ≥ 2N, then m ≤ x. Otherwise the total is at most the sum of 1/j for x < j ≤ N, at most log(N/x) ≤ log(5/2) < 1 by integration (e > 1+1+1/2). Thus two consecutive omitted integers x,x+1 with 2N/5 ≤ x < N are impossible. Also k ≥ 1+(N−m)/2, and m ≤ ceil(2N/5), so a counterexample would need more than 3·10^330 terms.

For a prime r with N < r², let J be the indices j for which rj is selected. Necessarily

    sum over j in J of j^(-1) = 0 modulo r.

Indeed multiply the unit-fraction equation by r and reduce modulo r after cancellation. Every remaining denominator is invertible. If floor(N/r) ≤ 4 and r ≥ 29, any nonempty J would give, after multiplication by 12, an integer between 1 and 12+6+4+3 = 25 divisible by r. Hence all multiples of r are omitted.

Now suppose p ≥ 29 and q = 2p+1 are both prime. For every

    2p+1 ≤ N ≤ 5p−1

the preceding test excludes both 2p and q, and 5(2p) ≥ 2N. This proves the obstruction throughout that interval. The upper endpoint matters even when the modular argument works farther, because m might then exceed 2p.

## Exact finite verification

Run `python3 verify.py` with `cover.txt` beside the script. Only the Python standard library is needed. The saved output is in `check.txt`.

* For N from 2 through 10, the verifier descends from N by steps of one or two, testing equality at every node with rational arithmetic. It prunes excess sums and deficits that cannot be filled even by all smaller allowed integers.
* For 11 through 58 it excludes the largest power of two ≤ N, since multiplying by that power and reducing modulo two would leave only its own term odd if selected. For each prime r > sqrt(N) up to N, it starts with residue set {0} and adjoins its translate by each successive inverse 1/j modulo r through floor(N/r). This enumerates all subset sums by induction. If no translate contains zero, every multiple is excluded. The script checks that N itself is excluded or that an excluded adjacent pair meets the interval test.
* Twelve trial-divided pairs starting at p = 29 extend the bound to 2,066,004. Each subsequent row (k,n,a) in cover.txt encodes p = k·2^n+1 and q = 2p+1. Here k is a local coefficient. Each row checks 2p ≤ previous bound < 5p−1 and extends the bound to 5p−1. All 817 rows passed.

For clarity, the primality checks are proofs. The verifier checks 0 < k < 2^n and a^((p−1)/2) ≡ −1 mod p. For every prime divisor d of p the order of a divides p−1 but does not divide (p−1)/2. Thus 2^n divides d−1, so d ≥ 2^n+1 > sqrt(p). This forces p prime even if k is even. It next checks 2^p ≡ −1 mod q. For any prime divisor d of q the order of 2 is 2 or 2p. Order 2 would force d = 3. The verifier explicitly checks q % 3 != 0. Hence d ≥ 2p+1 and q is prime. No probable-prime decisions are used in verification.
