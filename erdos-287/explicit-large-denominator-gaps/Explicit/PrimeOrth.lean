import Explicit.FullMoment
namespace Explicit.Distribution
open LargeGaps Finset Design SieveBound
open scoped Classical ComplexConjugate
noncomputable section
variable {N p q r : ℕ} {l u : ℝ} [NeZero q]

theorem prime_orth (v : q ≤ maxLevel N) (c : p.Coprime q) (a : r.Coprime q)
    (b : (q:ℝ) ≤ l) (s : l ≤ u) :
    (q.totient:ℂ) * along l u q r thetaWeight =
      ∑ x ∈ full N p, if x.q ∣ q then conj (x.val r)*primeInterval x l u else 0 := by
  have e (n : ℕ) :
      ((if n ≡ r [MOD q] then thetaWeight n else 0 : ℝ):ℂ) =
      if n ≡ r [MOD q] then logWeight n else 0 := by split <;> simp [logWeight]
  simp only [along,Complex.ofReal_sum,prime_block _ s,block,mul_sum,sum_filter,e,mul_ite,
    mul_zero,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun n t => ?_
  by_cases g : n.Prime
  · have e := b.trans_lt ((Nat.floor_lt ((Nat.cast_nonneg q).trans b)).mp (mem_Ioc.mp t).1)
    have k := g.coprime_iff_not_dvd.mpr (fun y => e.not_ge (Nat.cast_le.mpr (Nat.le_of_dvd
      (NeZero.pos q) y)))
    have o := congrArg (fun w : ℂ => w * logWeight n) (full_orth v c a k)
    simp only [ite_mul,zero_mul,sum_mul] at o
    refine o.trans (sum_congr rfl (fun x _ => ?_))
    split <;> ring
  · simp [logWeight,thetaWeight,g]
end
end Explicit.Distribution
