import Explicit.TripleCost
namespace Explicit.Products
open Real Distribution LargeGaps Finset
noncomputable section
variable {H M Q F : ℕ}

theorem induction_weight (h : 1 ≤ H) (f : 0 < F) (S : Finset ℕ)
    (v : ∀ q ∈ S, F*q ∈ Icc 1 Q) :
    ∑ q ∈ S, Design.copies (3*H) q * (4^q.primeFactors.card/q) ≤
      (1+log Q)^(40*H) := by
  have g : (1:ℝ) ≤ H := by exact_mod_cast h
  have e := log_moment Q (40*H-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 40*H)] at e
  refine le_trans (sum_le_sum ?_) (le_trans (sum_le_sum_of_subset_of_nonneg
    (s := S) (f := charge (40*H-1)) ?_ (fun _ _ _ => charge_nn _ _)) e)
  · intro q _
    rw [Design.copies,charge,← mul_div_assoc,← mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  · intro q i
    obtain ⟨a,b⟩ := mem_Icc.mp (v q i)
    exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left a,(Nat.le_mul_of_pos_left q f).trans b⟩

theorem moment_scale (h : 10000 ≤ H) (m : onset H ≤ M) {j : ℕ}
    (t : j ≤ 40*H) :
    (1+log (maxLevel (scale M)))^j ≤ exp (Z (scale M)/10000) := by
  have a : (10000:ℝ) ≤ H := by exact_mod_cast h
  apply log_absorb h m (level_range h m).2
  refine (Nat.cast_le.mpr t).trans ?_
  push_cast
  exact (by nlinarith : 40*(H:ℝ) ≤ (H:ℝ)^2).trans (pow_le_pow_right₀ (by linarith) (by decide))
end
end Explicit.Products
