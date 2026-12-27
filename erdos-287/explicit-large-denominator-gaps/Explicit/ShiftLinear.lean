import Explicit.ErasedLimit
namespace Explicit
open LargeGaps Finset MeasureTheory Real Design
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (T : Transform ι μ) (i : ι) {H N q : ℕ}

theorem shift_linear (a : 0 < log N) (p : 0 < q) (z : β) :
    ‖shiftFactor T i (coord N q) z‖ ≤ 2*((log N)⁻¹*‖T.x z i‖)*q := by
  have u : 0 ≤ (T.x z i).re := by rw [T.hx]; norm_num
  have r := Local.wave_dist p u (inv_pos.mpr a).le (le_refl _)
  rw [pWave,Complex.cpow_def_of_ne_zero (by exact_mod_cast p.ne'),← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg q)] at r
  unfold shiftFactor coord
  rw [Complex.ofReal_div,show -T.x z i * ((log q:ℂ) / (log N:ℂ)) =
    (log q:ℂ) * (-((log N)⁻¹:ℝ) * T.x z i) by push_cast; ring]
  refine r.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < q by positivity)]

theorem spike_coord (h : 10000 ≤ H) (x : ι → ℂ) (j : ι) : ‖x j‖ ≤ spike H x := by
  rcases le_total ‖x j‖ 1 with a | a
  · exact a.trans (spike_ge _ _)
  exact (le_self_pow₀ a (show 128*H ≠ 0 by omega)).trans
    ((single_le_sum (f := fun k => ‖x k‖^(128*H)) (fun _ _ => by positivity)
      (mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))

namespace Design
variable {k p : ℕ} (D : Design k H p) (A : Spectrum ι μ)
theorem principal_coord {L : ℝ} (a : 10 ≤ L) (d : Fintype.card ι ≤ H) (z : β) (j : ι) :
    ‖A.x z j‖ * ‖D.principal A L⁻¹ z‖ ≤
      D.multiplierAt (Fintype.card ι) L⁻¹ * envelope A H z := by
  have u : 0 < L := by linarith
  have c := (by positivity : 0 ≤ L⁻¹^(2*H)).trans (D.multiplier_floor a d)
  rw [principal,norm_mul,Complex.norm_of_nonneg c,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    ((spike_coord D.large _ j).trans (le_mul_of_one_le_right
      (zero_le_one.trans (spike_ge _ _)) (spike_ge _ _)))
    (kernel_weight A z) (norm_nonneg _) (zero_le_one.trans
      (one_le_mul_of_one_le_of_one_le (spike_ge _ _) (spike_ge _ _)))) c
end Design
end
end Explicit
