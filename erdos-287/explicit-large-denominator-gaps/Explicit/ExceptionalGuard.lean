import Explicit.ExceptionalLimit
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
set_option maxRecDepth 8192
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (r : RampData) (q : Above (H^2))

theorem exceptional_guard (m : onset H ≤ M) (a : q.val ∣ D.forbidden)
    (b : ¬q.val ∣ D.modulus) (u : q.val ∈ tinyPrimes (scale M))
    (v : r.edge ≤ 0.486451750) (w : r.stretch = 1) :
    D.forcedSum l e (guardLines r) 1 (scale M) q.val/(D.energy m l).K ≤
      1/10^40 + (1/(q.val:ℝ))^2/10^100 := by
  have t := guard_tight r v
  have f := D.exceptional_limit l e (guardLines r) 1 q m a b (by linarith)
  have g := D.attached_estimate l e (guardLines r) (guardLines r) m false (by simp)
  simp only [show Bool.false.toNat = 0 from rfl,Nat.sub_zero] at g
  refine (D.forced_scale l m u t (by positivity) f g).trans ?_
  apply add_le_add _ le_rfl
  have z : (10:ℝ)^130 ≤ q.val := by
    have y : (0:ℝ) < H := by exact_mod_cast D.dim_pos
    have j : (10:ℝ)^130 ≤ H := by
      rw [← log_le_log_iff (by positivity) y,log_pow]
      norm_num
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
    exact j.trans (by exact_mod_cast (show H ≤ q.val from (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans q.property.2.le))
  rw [← mul_div_assoc,← add_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [z,guard_energy D.smooth_order r w]
end
end Explicit.Design
