import Explicit.SmoothMean
import Explicit.MovedCap
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (e : Order k H 2) (R : Fin 2 → RampData) (i : Fin 2) (q : Above (H^2))
def longPart (H N : ℕ) (r : RampData) (q : ℕ) :=
  202*(r.shiftEnergy (1000*H) (coord N q)/q) +
    2*(1/(10^100*(log N)^(1/8:ℝ)))*(1/q)

theorem regular_long (m : onset H ≤ M) (a : ¬q.val ∣ D.forbidden)
    (u : q.val ∈ tinyPrimes (scale M)) (h : Fits R) (w : ∀ x, (R x).stretch = 1) :
    D.forcedSum l e R i (scale M) q.val/(D.energy m l).K ≤
      longPart H (scale M) (R i) q.val + (1/(q.val:ℝ))^2/10^100 := by
  have y := D.log_pos_scale m
  have z : 0 ≤ coord (scale M) q.val := div_nonneg (log_natCast_nonneg _) y.le
  have f := D.moved_cycle l e R i q a
    (by have := (onset_room D.large m).1;omega : 1 < scale M) (radius_fits R h) z
  have g := D.moved_estimate l e R i q m a z
  dsimp only at g
  refine (D.smooth_forced l e i R m h q.property.1 (fun b => a (dvd_mul_of_dvd_right b p)) u f
    (by positivity) (prod_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _) g).trans ?_
  unfold longPart
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  rw [← mul_div_assoc]
  have mcap := moved_cap R i (coord (scale M) q.val) D.smooth_order w
  unfold movedMass at mcap
  exact div_le_div_of_nonneg_right (by linarith only [mcap]) (by positivity)

theorem exceptional_long (m : onset H ≤ M) (a : q.val ∣ D.forbidden)
    (b : ¬q.val ∣ D.modulus) (u : q.val ∈ tinyPrimes (scale M))
    (h : Fits R) (w : ∀ x, (R x).stretch = 1) :
    D.forcedSum l e R i (scale M) q.val/(D.energy m l).K ≤
      1/10^40 + (1/(q.val:ℝ))^2/10^100 := by
  have f := D.exceptional_cycle l e R i q m a b (radius_fits R h)
  have g := D.attached_estimate l e R R m false (by simp)
  simp only [show Bool.false.toNat = 0 from rfl,Nat.sub_zero] at g
  have c := energy_cap R R D.smooth_order w
  refine (D.smooth_forced l e i R m h q.property.1 b u f (by positivity) c.1 g).trans ?_
  apply add_le_add _ le_rfl
  have z : (10:ℝ)^130 ≤ q.val := by
    have y : (0:ℝ) < H := by exact_mod_cast D.dim_pos
    have j : (10:ℝ)^130 ≤ H := by
      rw [← log_le_log_iff (by positivity) y,log_pow]
      norm_num
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
    exact j.trans (by exact_mod_cast (show H ≤ q.val from (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans q.property.2.le))
  rw [← mul_div_assoc,← add_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [z,c.2]
end
end Explicit.Design
