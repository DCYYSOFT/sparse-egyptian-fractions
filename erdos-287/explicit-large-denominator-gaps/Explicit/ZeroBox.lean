import Explicit.CrossPositive
namespace Explicit.Distribution
open Real Metric
noncomputable section
variable {B α t β : ℝ}

structure Box (B α : ℝ) : Prop where
  large : 1000 ≤ B
  pos : 0 < α
  budget : α*B = 1/10^8

structure Candidate (B α β t : ℝ) : Prop where
  low : 1-α/100 ≤ β
  high : β ≤ 1
  ordinate : |t| ≤ 2*exp (4*B)

namespace Box
variable (U : Box B α)
include U
theorem tiny : α ≤ 1/1000 := by nlinarith [U.budget,U.large,U.pos]
theorem pole : α * poleSignal (1+α) 0 ≤ 1.001 := by
  have e := right_signal U.large U.pos (by linarith [U.tiny])
    (show |(0:ℝ)| ≤ 4*exp (4*B) by rw [abs_zero]; positivity)
  have a := mul_le_mul_of_nonneg_left e U.pos.le
  rw [mul_add,show α*(α/(α^2+0^2)) = 1 by have := U.pos;norm_num;field_simp] at a
  linarith [U.budget]

theorem pole_far (g : |t| ≤ 4*exp (4*B)) (v : α ≤ |t|) :
    α * poleSignal (1+α) t ≤ 0.501 := by
  have p := U.pos
  have w := mul_le_mul_of_nonneg_left (right_signal U.large p (by linarith [U.tiny]) g) p.le
  have a := pow_le_pow_left₀ p.le v 2
  rw [sq_abs] at a
  have j : α*(α/(α^2+t^2)) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  rw [mul_add] at w
  linarith [U.budget]

theorem pole_distant (g : |t| ≤ 4*exp (4*B)) (v : 10*α ≤ |t|) :
    α * poleSignal (1+α) t ≤ 0.011 := by
  have p := U.pos
  have w := mul_le_mul_of_nonneg_left (right_signal U.large p (by linarith [U.tiny]) g) p.le
  have a := pow_le_pow_left₀ (by linarith) v 2
  rw [sq_abs] at a
  have j : α*(α/(α^2+t^2)) ≤ 1/100 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  rw [mul_add] at w
  linarith [U.budget]

theorem distance (t : ℝ) : dist (atHeight (1+α) t) (atHeight 2 t) ≤ 11/10 := by
  rw [height_distance,abs_le];constructor <;> linarith [U.pos,U.tiny]
theorem candidate_dist (g : Candidate B α β t) :
    dist (atHeight β t) (atHeight 2 t) < 5/4 := by
  rw [height_distance,abs_lt];constructor <;> linarith [U.tiny,g.low,g.high]

theorem gain (g : Candidate B α β t) :
    0.99 ≤ α * (1/(atHeight (1+α) t - atHeight β t)).re := by
  rw [sub_height,phase_recip,sub_self,← mul_div_assoc,le_div_iff₀]
  · nlinarith [g.low,g.high,U.pos,mul_nonneg (show 0 ≤ 1+α-β by linarith [g.high,U.pos])
      (show 0 ≤ β-(1-α/100) by linarith [g.low])]
  · have : 0 < 1+α-β := by linarith [U.pos,g.high]
    positivity
end Box
end
end Explicit.Distribution
