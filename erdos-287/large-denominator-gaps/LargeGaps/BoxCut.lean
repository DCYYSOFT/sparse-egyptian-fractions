import LargeGaps.BoxMass
namespace LargeGaps
open Finset
noncomputable section

def boxes (ι : Type*) [Fintype ι] [DecidableEq ι] (J : ℕ) (T : ℝ) :=
  univ.filter (fun f : ι → Fin J => boxWidth f ≤ T)

variable (ι : Type*) [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem mass_upper (J : ℕ) (T : ℝ) :
    ∑ f ∈ boxes ι J T, boxMass f ≤ (binTotal J)^(Fintype.card ι) := by
  rw [← total_mass]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => (mass_pos f).le)

theorem mass_lower (hJ : 0 < J) {T ε : ℝ} (ht : 0 < T)
    (he : (Fintype.card ι:ℝ)*J ≤ T*ε) :
    (1-ε)*(binTotal J)^(Fintype.card ι) ≤ ∑ f ∈ boxes ι J T, boxMass f := by
  have e := total_one hJ
  have m : (∑ f : ι → Fin J, boxMass f * boxWidth f) ≤
      T*ε*(binTotal J)^(Fintype.card ι) := by
    have pos : 0 ≤ ∑ f : ι → Fin J, boxMass f * boxWidth f :=
      sum_nonneg (fun f _ => mul_nonneg (mass_pos f).le
        (sum_nonneg fun i _ => (bin_pos _).le))
    apply (le_mul_of_one_le_right pos e).trans
    rw [width_mass]
    exact mul_le_mul_of_nonneg_right he (pow_nonneg (by linarith) _)
  have b : T * (binTotal J)^(Fintype.card ι) ≤
      T * (∑ f ∈ boxes ι J T, boxMass f) + ∑ f : ι → Fin J, boxMass f * boxWidth f := by
    rw [← total_mass,boxes,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro f _
    split
    · exact le_add_of_nonneg_right (mul_nonneg (mass_pos f).le
        (sum_nonneg fun i _ => (bin_pos _).le))
    · rename_i n
      rw [mul_zero,zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge n) (mass_pos f).le
  apply le_of_mul_le_mul_left _ ht
  linarith
end
end LargeGaps
