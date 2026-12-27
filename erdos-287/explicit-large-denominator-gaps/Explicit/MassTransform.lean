import Explicit.MassCore
namespace Explicit.Design
open Geometry LargeGaps Finset MeasureTheory Real
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable {β : Type*} [MeasurableSpace β] {μ : Measure β} [SigmaFinite μ]

theorem real_error {u v : ℝ} {z : ℂ} (e : ‖z-(u:ℂ)‖ ≤ v) :
    |z.re-u| ≤ v := by
  simpa only [Complex.sub_re,Complex.ofReal_re] using
    (Complex.abs_re_le_norm (z-u)).trans e

theorem mass_transform (m : onset H ≤ M) (T : Transform (Label k) μ)
    (hf : ∀ r, (∀ i, 0 ≤ r i) → T.inverse r = (D.tailIntegral l r:ℂ))
    (he : (∫ r, T.mixed r ^ 2 ∂orthant (Label k)) = (D.massCore l:ℂ))
    (hi : Integrable (loneWeight T H) μ)
    (hb : (∫ z, loneWeight T H z ∂μ) ≤ momentCap H) : D.mass_bound m l := by
  apply mass_close (D.energy m l).ip (D.mass_limit m l T hf)
  let L := log (scale M)
  let C := D.multiplierAt H L⁻¹
  let X := ∫ z, loneWeight T H z ∂μ
  let B := D.width*scale M/D.modulus
  have h : Fintype.card (Label k) = H := by simp [Label,Vertex,D.size]
  have e := D.square_error T m false (by simpa using h) hi
  dsimp only at e
  rw [h,he,← Complex.ofReal_mul] at e
  have r : |(D.mainIntegral T.square 0 L⁻¹).re - C*D.massCore l| ≤
      2*C*L^(-(3/8):ℝ)*X^2 := real_error e
  have u : 0 ≤ X := by
    apply integral_nonneg
    intro z
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (zero_le_one.trans (spike_ge _ _)))
      (prod_nonneg fun _ _ => sq_nonneg _)
  have p : 0 < L := D.log_pos_scale m
  have c : 0 ≤ C := (by positivity : 0 ≤ L⁻¹^(2*H)).trans
    (D.multiplier_floor (log_ten D.large m) le_rfl)
  have b : 0 ≤ B := div_nonneg (mul_nonneg ((exp_pos _).trans D.endpoints.1).le
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have g := (mul_le_mul_of_nonneg_left (D.cap_core l m u hb) c)
  rw [D.I_eq l m,← mul_sub,abs_mul,abs_of_nonneg b,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [g,r]) b
end
end Explicit.Design
