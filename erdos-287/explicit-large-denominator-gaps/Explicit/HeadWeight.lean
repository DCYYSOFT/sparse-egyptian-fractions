import Explicit.ConductorCost
import Explicit.P2
namespace Explicit.Distribution
open Real LargeGaps Finset
noncomputable section
variable {H R : ℕ}

theorem head_weight (I : Finset PrimitiveChar) (u : ∀ x ∈ I, x.q ≤ R)
    (J : ℕ) : ∑ x ∈ I, charge J x.q ≤ R * (1 + log R)^(J+1) := by
  rw [← sum_fiberwise_of_maps_to (s := I) (g := PrimitiveChar.q) (t := Icc 1 R)
    (fun x hx => mem_Icc.mpr ⟨x.pos,u x hx⟩)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_moment R J) (Nat.cast_nonneg R))
  rw [mul_sum]
  refine sum_le_sum fun q h => ?_
  have v := mem_Icc.mp h
  have e : ((I.filter fun x => x.q = q).card:ℝ) ≤ R := by
    exact_mod_cast (PrimitiveChar.count_level I q v.1).trans v.2
  refine le_trans (le_of_eq (sum_congr rfl (g := fun _ => charge J q)
    (fun x t => congrArg (charge J) (mem_filter.mp t).2))) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right e (charge_nn J q)

theorem head_bound (I : Finset PrimitiveChar) (u : ∀ x ∈ I, x.q ≤ R)
    (F : PrimitiveChar → ℝ) {B : ℝ} (b : 0 ≤ B) (v : ∀ x ∈ I, F x ≤ B) :
    ∑ x ∈ I, conductorWeight H x.q * F x ≤ R * (1+log R)^(100*H+1) * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (head_weight I u (100*H)) b)
  rw [sum_mul]
  refine sum_le_sum fun x t => (mul_le_mul_of_nonneg_left (v x t)
    (by unfold conductorWeight;positivity : 0 ≤ conductorWeight H x.q)).trans ?_
  apply mul_le_mul_of_nonneg_right _ b
  unfold conductorWeight charge
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith
end
end Explicit.Distribution
