import LargeGaps.LocalDiff
namespace LargeGaps
open Finset
variable {ι : Type*}

theorem product_error {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1/2)
    (f g : ι → ℂ) (s : Finset ι) (low : ∀ i ∈ s, ‖f i-1‖ ≤ 8*t)
    (err : ∀ i ∈ s, ‖f i-1-g i‖ ≤ 14*t^2) :
    ‖(∏ i ∈ s, f i)-1‖ ≤ 32^s.card*t ∧
    ‖(∏ i ∈ s, f i)-1-(∑ i ∈ s, g i)‖ ≤ 32^s.card*t^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [a]
  | @insert i s hi ih =>
    obtain ⟨p,q⟩ := ih (fun j hj => low j (mem_insert_of_mem hj))
      (fun j hj => err j (mem_insert_of_mem hj))
    have u := low i (mem_insert_self ..)
    have v := err i (mem_insert_self ..)
    let P := ∏ j ∈ s, f j
    let S := ∑ j ∈ s, g j
    let C : ℝ := 32^s.card
    have cp : 1 ≤ C := one_le_pow₀ (by norm_num)
    have cross : ‖(f i-1)*(P-1)‖ ≤ 8*C*t^2 := by
      rw [norm_mul]
      exact (mul_le_mul u p (norm_nonneg _) (by positivity)).trans (le_of_eq (by unfold C; ring))
    rw [prod_insert hi, sum_insert hi,card_insert_of_notMem hi,pow_succ]
    change ‖f i*P-1‖ ≤ C*32*t ∧ ‖f i*P-1-(g i+S)‖ ≤ C*32*t^2
    constructor
    · rw [show f i*P-1 = (f i-1)*(P-1)+(f i-1)+(P-1) by ring]
      apply (norm_add_le _ _).trans
      apply (add_le_add ((norm_add_le _ _).trans (add_le_add cross u)) p).trans
      change 8*C*t^2+8*t+C*t ≤ C*32*t
      nlinarith [mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith) (by linarith : 0 ≤ C)]
    · rw [show f i*P-1-(g i+S) = (f i-1)*(P-1)+(f i-1-g i)+(P-1-S) by ring]
      apply (norm_add_le _ _).trans
      apply (add_le_add ((norm_add_le _ _).trans (add_le_add cross v)) q).trans
      change 8*C*t^2+14*t^2+C*t^2 ≤ C*32*t^2
      nlinarith [mul_le_mul_of_nonneg_right cp (sq_nonneg t)]
end LargeGaps
