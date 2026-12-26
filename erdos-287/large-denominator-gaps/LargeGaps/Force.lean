import LargeGaps.Stabilize
import LargeGaps.Trim
namespace LargeGaps
open Finset
noncomputable section
variable {ι : Type*} {w : ℕ}

theorem piece_small (p : Above w) {t : ℝ} (ht : 0 < t) {x : ι → ℂ}
    (hx : ∀ i, 1 ≤ (x i).re) (j : Option ι) :
    ‖wavePiece p.val t x j‖ ≤ 1 := by
  cases j with
  | none => simp [wavePiece]
  | some i =>
    rw [wavePiece,norm_neg]
    exact pWave_bound p.property.1.pos (zero_le_one.trans (hx i)) ht.le

theorem entry_small (p : Above w) {t : ℝ} (ht : 0 < t) {x y : ι → ℂ}
    (hx : ∀ i, 1 ≤ (x i).re) (hy : ∀ i, 1 ≤ (y i).re) {j : Pick ι} (hj : j ≠ none) :
    ‖entry 1 x y t p.val j‖ ≤ 2/(p.val:ℝ) := by
  rw [entry,norm_mul,norm_mul]
  refine (mul_le_of_le_one_right (by positivity) (piece_small p ht hy _)).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (piece_small p ht hx _)).trans ?_
  obtain ⟨k,rfl⟩ := Option.ne_none_iff_exists'.mp hj
  obtain ⟨l,_,nz⟩ := local_den (by positivity) (above_half p) (x := 1) (by simp)
  rw [cost,Complex.ofReal_one,mul_comm (1:ℂ),norm_div,div_le_iff₀ (norm_pos_iff.mpr nz),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  convert mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ 2/p.val by positivity) using 1
  ring

variable [Fintype ι]
theorem raw_large (p : Above w) (hw : 12 * Fintype.card ι ≤ w)
    {t : ℝ} (ht : 0 < t) {x y : ι → ℂ}
    (hx : ∀ i, 1 ≤ (x i).re) (hy : ∀ i, 1 ≤ (y i).re) :
    1/2 ≤ ‖raw univ 1 x y t p.val‖ := by
  rw [local_choices,Fintype.sum_option,show entry 1 x y t p.val (none : Pick ι) = 1 by
    simp [entry,cost,wavePiece,mark]]
  have h := norm_sum_le_of_le (univ : Finset (ι × Fin 3))
    (fun j _ => entry_small p ht hx hy (j := some j) (by simp))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at h
  have a : (12:ℝ)*Fintype.card ι ≤ p.val := by exact_mod_cast hw.trans p.property.2.le
  have b : (Fintype.card ι:ℝ)*3*(2/p.val) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast p.property.1.pos)]
    linarith
  have c := norm_sub_norm_le (1:ℂ) (-(∑ j : ι × Fin 3, entry 1 x y t p.val (some j)))
  rw [norm_one,norm_neg,sub_neg_eq_add] at c
  linarith
end
end LargeGaps
