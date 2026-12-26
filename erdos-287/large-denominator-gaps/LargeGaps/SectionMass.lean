import LargeGaps.BoxSection
namespace LargeGaps
open Finset
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {J : ℕ}

omit [DecidableEq ι] in
theorem width_max (p : ι → Fin J) : boxWidth p ≤ Fintype.card ι * (2:ℝ)^J := by
  unfold boxWidth
  apply (sum_le_sum (fun i _ => show binWidth (p i) ≤ (2:ℝ)^J from
    pow_le_pow_right₀ (by norm_num) (p i).isLt.le)).trans
  rw [sum_const,nsmul_eq_mul,card_univ]

theorem all_completions {T : ℝ} (h : Fintype.card κ * (2:ℝ)^J ≤ T/2)
    (p : ι → Fin J) (hp : p ∈ boxes ι J (T/2)) :
    (completions κ T p).card = J^(Fintype.card κ) := by
  have e : completions κ T p = univ := by
    apply eq_univ_of_forall
    intro q
    apply mem_filter.mpr
    exact ⟨mem_univ _,by linarith [width_max q,(mem_filter.mp hp).2]⟩
  rw [e,card_univ,Fintype.card_fun,Fintype.card_fin]

def sectionMass (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (J : ℕ) (T : ℝ) := ∑ p : ι → Fin J, ((completions κ T p).card:ℝ)^2 * boxMass p

theorem section_upper (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (J : ℕ) (T : ℝ) : sectionMass ι κ J T ≤
      ((J:ℝ)^Fintype.card κ)^2 * (binTotal J)^Fintype.card ι := by
  rw [sectionMass,← total_mass,mul_sum]
  apply sum_le_sum
  intro p _
  have h := card_le_univ (completions κ T p)
  rw [Fintype.card_fun,Fintype.card_fin] at h
  apply mul_le_mul_of_nonneg_right _ (mass_pos p).le
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _

theorem section_lower {T ε : ℝ} (hJ : 0 < J) (ht : 0 < T)
    (h : Fintype.card κ * (2:ℝ)^J ≤ T/2)
    (he : (Fintype.card ι:ℝ)*J ≤ T/2*ε) :
    ((J:ℝ)^Fintype.card κ)^2 * ((1-ε)*(binTotal J)^Fintype.card ι) ≤ sectionMass ι κ J T := by
  apply (mul_le_mul_of_nonneg_left (mass_lower ι hJ (by positivity) he)
    (sq_nonneg _)).trans
  rw [mul_sum,sectionMass]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (boxes ι J (T/2)))
    (fun p _ _ => mul_nonneg (sq_nonneg _) (mass_pos p).le))
  apply sum_le_sum
  intro p hp
  rw [all_completions h p hp,Nat.cast_pow]
end
end LargeGaps
