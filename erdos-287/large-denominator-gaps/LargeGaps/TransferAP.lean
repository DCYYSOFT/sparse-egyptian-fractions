import LargeGaps.AffineWindow
import LargeGaps.Slope
import LargeGaps.LogSaving
namespace LargeGaps.Design
open Filter Finset Lines
noncomputable section
variable {h : ℕ} {L : Lines (Fin h)} {a b δ : ℝ} (D : Design L a b δ)

theorem theta_affine (i : Fin h) (ha : 0 < a) (hb : 0 < b) (N q x : ℕ) :
    residueTheta L i a b N q x =
    thetaWindow (L.A i*a) (L.A i*b) (L.B i) N (L.A i*q) (L.eval x i) := by
  unfold residueTheta thetaWindow eval
  rw [← affine_window ha hb (L.pos i),sum_image]
  intro n _ m _ eq
  exact Nat.eq_of_mul_eq_mul_left (L.pos i) (Nat.add_right_cancel eq)

theorem theta_transfer (i : Fin h) (N : ℕ) (E : ℕ → ℝ)
    (est : ∀ q : ℕ, 0 < q → ∀ x : ℕ, x.Coprime (L.A i * modulus D.w * q) →
      |thetaWindow (L.A i*a) (L.A i*b) (L.B i) N (L.A i * modulus D.w * q) x -
        (L.A i*b-L.A i*a)*N/(L.A i * modulus D.w * q).totient| ≤ E q) :
    D.controls i N E := by
  intro q hq co x hx
  have t := est q hq (L.eval x i) (by rw [mul_assoc]; exact Screen.eval_unit i x hx)
  rw [mul_assoc (L.A i),D.screen.slope_totient i hq co,Nat.cast_mul,Nat.cast_mul] at t
  rw [theta_affine i D.left (D.left.trans D.room)]
  have p := L.pos i
  rw [show ((L.A i:ℝ)*b-L.A i*a)*N/(L.A i*((modulus D.w).totient*(q.totient:ℝ))) =
    (b-a)*N/(modulus D.w).totient * (q.totient:ℝ)⁻¹ by rw [← mul_sub]; field_simp] at t
  exact t
end
end LargeGaps.Design
