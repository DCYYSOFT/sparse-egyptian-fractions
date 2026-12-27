import Explicit.PathExpand
namespace Explicit.Design
open Geometry LargeGaps Real Finset
open Explicit.Oscillation
open scoped Classical
noncomputable section
variable {k H p q M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (e : Order k H 2) (i j : Fin 2)
set_option maxHeartbeats 600000 in
theorem path_error (m : onset H ≤ M) (v : q = 1 ∨ q.Prime) (u : q.Coprime D.modulus)
    (b : (q:ℝ) ≤ exp (log (scale M)/10^70)) (ne : j ≠ i)
    (w : FourWeights (scale M)) {up : Bool} (W : D.PairWindow up) (V : ℕ → ℝ)
    (rep : ∀ n, q ∣ D.F n (e (.inr i)) → w.matchesAt D e i j V q n) :
    let N := scale M
    let T := D.longPeriod q N
    let X := D.selectedLong e i q (fun n => D.removed l e N n ^ 2 * V n)
    |W.total D N X - (∑ n ∈ D.fullGrid T, X n) * (N/(T:ℝ) * (∫ x : ℝ, W.f x).re)| ≤
      3*(N:ℝ)^(1-tinyPower/2) := by
  intro N T X
  let B := max (D.longCeiling N) (D.longCeiling T)
  let A := fun f : D.PathIndex B q => ∑ n ∈ Ioc 0 N, D.pathEval e i j f w n * W.f ((n:ℝ)/N)
  let C := fun f : D.PathIndex B q => ∑ n ∈ Ioc 0 T,
    D.pathEval e i j f w n * ((N:ℂ)/T * ∫ x : ℝ, W.f x)
  have h : 1 < N := by unfold N;have := (onset_room D.large m).1;omega
  have g := D.path_average l m W (D.pathWeight l e N) A C
    (D.osc_mass (D.controlPool B q) l e m) (fun f hf => D.path_config e i j f m v u b ne
      (by rw [two_mul];exact twin_size _ (D.section_narrow l e) (D.section_narrow l e) h f hf) w W)
  unfold A C at g
  rw [D.path_expand l e i j v u w V rep (le_max_left _ _ : D.longCeiling N ≤ B)
      (fun n => W.f ((n:ℝ)/N)),
    D.path_expand l e i j v u w V rep (le_max_right _ _ : D.longCeiling T ≤ B)
      (fun _ => (N:ℂ)/T * ∫ x : ℝ, W.f x),← sum_mul,← Complex.ofReal_sum] at g
  have z := (Complex.abs_re_le_norm _).trans g
  rw [show (N:ℂ)/T = ((N/(T:ℝ):ℝ):ℂ) by push_cast; rfl] at z
  simp only [Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at z
  exact z
end
end Explicit.Design
