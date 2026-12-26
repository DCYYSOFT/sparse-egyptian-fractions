import LargeGaps.Ordinary
namespace LargeGaps
open Finset MeasureTheory
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {s : ℝ}

theorem exact_log (w : ℕ) (hn : 1 < N) (S : Finset κ) (f : κ → ι → SmoothLine)
    (hs : s ≤ 2) (h : narrow (tensorSum S f) s) :
    (combination S f).square.mainTerm w 0 (Real.log N)⁻¹ =
    ((signedMean false (cutoff w (N^2)) (tensorSum S f) (Real.log N)⁻¹ *
      Real.log N ^ Fintype.card ι : ℝ):ℂ) := by
  have pos : (1:ℝ)<N := by exact_mod_cast hn
  have p := Real.log_pos pos
  have hf : upperSupport (combination S f).inverse 2 := by
    intro r hr nz j
    apply le_trans _ hs
    apply narrow_coord h r hr _ j
    intro e
    apply nz
    rw [combination_value]
    simpa only [tensorSum,Complex.ofReal_sum,Complex.ofReal_prod,Complex.ofReal_zero] using
      congrArg Complex.ofReal e
  have b := (combination S f).bounded_square hf (inv_pos.mpr p)
  rw [div_inv_eq_mul,mul_comm (2:ℝ),← Real.rpow_def_of_pos (by positivity),
    Real.rpow_two,← Nat.cast_pow,Nat.ceil_natCast] at b
  have t := (combination S f).square.exact_mean (cutoff_covers w (N^2)) false (inv_pos.mpr p) b
  have e : (combination S f).square.inversePair (Real.log N)⁻¹ =
      fun r q => (combination S f).coefficient (Real.log N)⁻¹ r *
        (combination S f).coefficient (Real.log N)⁻¹ q :=
    funext (fun r => funext (fun q => (combination S f).square_pair _ r q))
  rw [e,combo_mean,card_univ,Complex.ofReal_inv,inv_pow,inv_mul_eq_div,selector] at t
  simp only [Bool.false_eq_true,ite_false] at t
  rw [Complex.ofReal_mul,Complex.ofReal_pow,t,div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr p.ne'))]
end
end LargeGaps
