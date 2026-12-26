import LargeGaps.Density
namespace LargeGaps
open Finset
noncomputable section
variable {w : ℕ}

theorem density_pos {d : ℕ} (hd : d ≤ w) (p : Above w) : 0 < density d 0 p := by
  have lt : (d:ℝ) < p.val := by exact_mod_cast hd.trans_lt p.property.2
  have pp := lt_trans (by positivity : 0 < (1:ℝ)) (show 1 < (p.val:ℝ) by
    exact_mod_cast p.property.1.one_lt)
  unfold density
  rw [sub_zero]
  exact div_pos (sub_pos.mpr ((div_lt_one pp).mpr lt))
    (pow_pos (by linarith [above_half p]) _)

theorem density_product {d : ℕ} (hd : d ≤ w) :
    Multipliable (density (w := w) d 0) ∧ 0 < ∏' p : Above w, density d 0 p := by
  have b (p : Above w) : ‖density d 0 p-1‖ ≤ tailBound d p := by
    have h := correction_error (range d) (by positivity) (above_half p)
      (by norm_num : |(0:ℝ)| ≤ 1) (fun _ => 1) (fun _ => 1)
      (fun _ _ => by simp) (fun _ _ => by simp)
    have eq := local_at_one (range d) (by norm_num : |(0:ℝ)| ≤ 1) p
    unfold factor at eq
    rw [eq,card_range,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real] at h
    exact h
  have s := (tail_summable w d).of_nonneg_of_le (fun _ => norm_nonneg _) b
  have m : Multipliable (density (w := w) d 0) := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable
      (f := fun p : Above w => density d 0 p - 1) s
  have nz : (∏' p : Above w, density d 0 p) ≠ 0 := by
    simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable
      (f := fun p : Above w => density d 0 p - 1)
      (fun p => by simpa using (density_pos hd p).ne') s
  exact ⟨m,lt_of_le_of_ne (ge_of_tendsto m.hasProd (Filter.Eventually.of_forall
    fun _ => prod_nonneg (fun p _ => (density_pos hd p).le))) (Ne.symm nz)⟩
end
end LargeGaps
