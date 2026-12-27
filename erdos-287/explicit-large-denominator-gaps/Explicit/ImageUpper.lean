import Explicit.Image
namespace Explicit.Design
open Geometry Sieve Real
noncomputable section
variable {k H p M : ℕ} (D : Design k H p)
theorem image_ratio (h : onset H ≤ M) (a : Label k) :
    D.S.slope a * (D.stop * scale M) + D.S.value D.r a <
      1000000000 * (D.S.slope a * (D.width * scale M)) := by
  have t : (D.S.value D.r a:ℝ) ≤ scale M := by
    have b := D.S.intercept_bound D.range_r a
    have c : 0 < K H * D.P := Nat.mul_pos D.S.pos D.P_pos
    change D.S.value D.r a ≤ 2*K H*D.P + 1 at b
    exact Nat.cast_le.mpr (b.trans (by linarith [D.at_scale h]))
  have v : (D.S.value D.r a:ℝ) ≤ D.S.slope a * (D.width * scale M) := by
    have r : D.S.value D.r a ≤ D.S.slope a := by
      apply Nat.le_of_mul_le_mul_right _ (D.S.local_pos a)
      rw [D.S.slope_spec,mul_comm,D.S.value_spec D.comp]
      exact (Nat.mul_lt_mul_of_pos_left D.range_r (D.S.bounds a).1)
    have g : 1 ≤ D.width * scale M := by
      rw [width_eq,one_div,inv_mul_eq_div,one_le_div (by have := D.size_pos; positivity)]
      rw [sizeFactor,← mul_assoc]
      exact_mod_cast D.at_scale h
    exact (Nat.cast_le.mpr r).trans (le_mul_of_one_le_right (by positivity) g)
  have e : D.stop = 40000002 * D.width := by rw [width_eq,stop]; ring
  have po : 0 < D.width := (exp_pos _).trans D.endpoints.1
  have r : (0:ℝ) < D.S.slope a := by exact_mod_cast D.S.slope_pos a
  have n : (0:ℝ) < scale M := by exact_mod_cast (show 0 < scale M from
    lt_of_lt_of_le (by decide) (onset_room D.large h).1)
  rw [e]
  linarith [mul_pos r (mul_pos po n)]

theorem image_upper {n : ℕ} (h : onset H ≤ M) (t : n ∈ D.window (scale M)) (a : Label k) :
    (D.F n a:ℝ) < scale M * exp ((H:ℝ)^6) := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast D.large
  have p : (0:ℝ) < scale M := by linarith [exp_pos ((H:ℝ)^5),(onset_room D.large h).2]
  have z : (n:ℝ) ≤ scale M := (D.domain.mp t).2.trans
    (mul_le_of_le_one_left p.le D.endpoints.2.2.2.le)
  have u := (D.bounds a).2.1
  have b := (D.bounds a).2.2.1.trans (onset_room D.large h).2
  have c : exp ((H:ℝ)^5) + 1 ≤ exp ((H:ℝ)^6) := by
    have v : (H:ℝ)^5 + 1 ≤ (H:ℝ)^6 := by
      nlinarith [one_le_pow₀ (show (1:ℝ) ≤ H by linarith) (n := 5),
        mul_le_mul_of_nonneg_right r (show 0 ≤ (H:ℝ)^5 by positivity)]
    refine le_trans ?_ (exp_le_exp.mpr v)
    rw [exp_add]
    nlinarith [exp_one_gt_two,one_le_exp (by positivity : 0 ≤ (H:ℝ)^5)]
  unfold F
  push_cast
  linarith [mul_le_mul u.le z (Nat.cast_nonneg n) (exp_pos _).le,mul_le_mul_of_nonneg_left c p.le]
end
end Explicit.Design
