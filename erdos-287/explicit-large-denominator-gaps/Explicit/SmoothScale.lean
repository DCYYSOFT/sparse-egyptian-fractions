import Explicit.SheetSmooth
namespace Explicit.Design
open Geometry LargeGaps Mark Real Finset
noncomputable section
variable {k H p q M : ℕ} {up : Bool} (D : Design k H p) (l : 1940400 ≤ log H)
variable (e : Order k H 2) (i : Fin 2) (R S : Fin 2 → RampData) (W : D.PairWindow up)

theorem smooth_scale (m : onset H ≤ M) (h : Fits R) (g : Fits S)
    (v : q = 1 ∨ q.Prime) (u : q.Coprime D.modulus)
    (b : (q:ℝ) ≤ exp (log (scale M)/10^70)) {V E B : ℝ}
    (eq : D.cycleSum l e R S i (scale M) q = (D.longPeriod q (scale M):ℝ)/D.modulus/q * V)
    (bp : 0 < B)
    (t : B*|V-D.multiplierAt H (log (scale M))⁻¹*(D.sectionCore l 2*E)| ≤
      D.multiplierAt H (log (scale M))⁻¹*D.sectionCore l 2) :
    |D.smoothSum l e i R S W (scale M) q/(D.energy m l).K - D.windowRatio W*(E/q)| ≤
      (1/(q:ℝ))^2/10^100 + 2*(1/B)*(1/q) := by
  let X := D.width*scale M/D.modulus
  let r := D.windowRatio W
  let K := (D.energy m l).K
  have x : 0 ≤ X := div_nonneg (mul_nonneg ((exp_pos _).trans D.endpoints.1).le
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have k : 0 < K := (D.actual l m).S.kp
  have a := D.smooth_error l e i R S W m h g v u b eq
  have y : 0 ≤ r := (D.ratio_bounds W).1
  apply (abs_sub_le _ (r*(X/q*V)/K) _).trans
  apply add_le_add
  · rw [← sub_div,abs_div,abs_of_pos k,div_le_iff₀ k,mul_comm _ K]
    exact a
  · let C := D.multiplierAt H (log (scale M))⁻¹
    let F := D.sectionCore l 2
    have eqK : X*(C*F) = K := D.ordinary_scale l m
    have cancel : X*(C*F)*K⁻¹ = 1 := by rw [eqK,mul_inv_cancel₀ k.ne']
    have z : r*(X/q*V)/K-r*(E/q) = (r*(X/q)/K)*(V-C*(F*E)) := by
      simp only [div_eq_mul_inv]
      linear_combination (r*E*(q:ℝ)⁻¹) * cancel
    change |r*(X/q*V)/K-r*(E/q)| ≤ _
    rw [z,abs_mul,abs_of_nonneg (by positivity : 0 ≤ r*(X/q)/K)]
    apply (mul_le_mul_of_nonneg_left ((le_div_iff₀' bp).mpr t)
      (by positivity : 0 ≤ r*(X/q)/K)).trans
    calc
      _ = r*(1/B)*(1/q) := by
        change r*(X/q)/K*(C*F/B) = _
        simp only [div_eq_mul_inv]
        linear_combination (r*B⁻¹*(q:ℝ)⁻¹) * cancel
      _ ≤ _ := by gcongr;exact (D.ratio_bounds W).2
end
end Explicit.Design
