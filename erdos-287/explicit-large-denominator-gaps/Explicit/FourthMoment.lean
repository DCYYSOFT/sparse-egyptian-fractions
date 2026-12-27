import Explicit.ShellCost
namespace Explicit.Distribution
open LargeGaps Finset Real
noncomputable section
variable {R H : ℕ} {I : Finset PrimitiveChar}

theorem square_charge (u : ∀ x ∈ I, x.q ≤ R) (J : ℕ) :
    ∑ x ∈ I, charge J x.q / x.q ≤ (1+log R)^(J+1) := by
  rw [← sum_fiberwise_of_maps_to (s := I) (g := PrimitiveChar.q) (t := Icc 1 R)
    (fun x t => mem_Icc.mpr ⟨x.pos,u x t⟩)]
  refine le_trans ?_ (log_moment R J)
  refine sum_le_sum fun q t => ?_
  have p : 0 < q := (mem_Icc.mp t).1
  have e : ((I.filter fun x => x.q = q).card:ℝ) ≤ q := by
    exact_mod_cast PrimitiveChar.count_level I q p
  refine le_trans (le_of_eq (sum_congr rfl (g := fun _ => charge J q / q)
    (fun x a => by rw [(mem_filter.mp a).2]))) ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right e (div_nonneg (charge_nn J q) (Nat.cast_nonneg _))).trans_eq ?_
  rw [mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
  rfl

def bonus (H q : ℕ) := ((100:ℝ)*H)^q.primeFactors.card

theorem fourth_charge (u : ∀ x ∈ I, x.q ≤ R) (H : ℕ) :
    ∑ x ∈ I, (bonus H x.q ^ 2 / x.q)^2 ≤ (1+log R)^((100*H)^4+1) := by
  refine le_trans ?_ (square_charge u ((100*H)^4))
  refine sum_le_sum fun x _ => ?_
  rw [div_pow,charge,div_div,← sq (x.q:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [bonus,← pow_mul,← pow_mul,show 2*2=4 by decide,
    mul_comm x.q.primeFactors.card,pow_mul]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) _
end
end Explicit.Distribution
