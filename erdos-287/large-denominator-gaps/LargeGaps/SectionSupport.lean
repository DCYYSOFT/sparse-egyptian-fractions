import LargeGaps.RestrictBox
namespace LargeGaps
open Finset MeasureTheory
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {a : ℝ} {J : ℕ}

theorem section_narrow (ha : 0 < a) (J : ℕ) (T : ℝ) :
    narrow (tensorSum (projected ι κ J T) (sectionLine ha)) (2*a*T) := by
  intro r _ hn
  obtain ⟨p,hp,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  have e : boxWidth p.2 ≤ T-boxWidth p.1 := (mem_filter.mp (mem_sigma.mp hp).2).2
  have b : 0 ≤ boxWidth p.2 := sum_nonneg fun i _ => (bin_pos _).le
  apply (sum_le_sum (fun i _ => box_support ha p.1 r h i)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change boxWidth p.1 ≤ T
  linarith

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem box_coord (ha : 0 < a) (p : ι → Fin J) (r : ι → ℝ)
    (h : ∏ i, (boxLine ha p i).f (r i) ≠ 0) (i : ι) :
    r i ≤ a*2^J := by
  apply (box_support ha p r h i).trans
  rw [binWidth,show 2*a*2^(p i).val = a*2^((p i).val+1) by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (p i).isLt) ha.le

theorem whole_coord (ha : 0 < a) (J : ℕ) (T : ℝ) (r : ι → ℝ)
    (hn : tensorSum (boxes ι J T) (boxLine ha) r ≠ 0) (i : ι) :
    r i ≤ a*2^J := by
  obtain ⟨p,_,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact box_coord ha p r h i

theorem section_coord (ha : 0 < a) (J : ℕ) (T : ℝ) (r : ι → ℝ)
    (hn : tensorSum (projected ι κ J T) (sectionLine ha) r ≠ 0) (i : ι) :
    r i ≤ a*2^J := by
  obtain ⟨p,_,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact box_coord ha p.1 r h i
end
end LargeGaps
