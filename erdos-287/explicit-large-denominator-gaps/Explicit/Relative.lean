import Explicit.PositiveFloor
namespace Explicit.Design
open Real Smoothing
noncomputable section
variable {k H p M : ℕ} (D : Design k H p)
include D in
theorem dim_pos : 0 < H := by have := D.large; omega

theorem relative (m : onset H ≤ M) {R : ℝ} (a : D.Z (scale M) * exp (-((H:ℝ)^5)) ≤ R) :
    exp (-((H:ℝ)^10)) ≤ R * (log (scale M))^H / scale M := by
  have h := D.large
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have n := D.log_pos_scale m
  have b : 3*(H:ℝ)^5 + 2 ≤ (H:ℝ)^10 := by
    have v : (10000:ℝ) ≤ (H:ℝ)^5 := r.trans (le_self_pow₀ (by linarith) (by decide : 5 ≠ 0))
    rw [show (H:ℝ)^10 = ((H:ℝ)^5)^2 by ring]
    nlinarith
  have c := mul_le_mul_of_nonneg_right (D.Z_floor m) (exp_pos (-((H:ℝ)^5))).le
  rw [← exp_add] at c
  refine (exp_le_exp.mpr (by linarith : -((H:ℝ)^10) ≤
    -(H:ℝ)^5-(H:ℝ)^5-2 + -((H:ℝ)^5))).trans (c.trans ?_)
  rw [div_mul_eq_mul_div,mul_right_comm (D.Z _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity)) (by positivity)

def slice (l : 1940400 ≤ log H) :=
  single (unit_pos D.dim_pos l) (exp_pos (0.99990*log H))
    (show 0 < 1000*H from Nat.mul_pos (by decide) D.dim_pos)
def cut := totalCut (show 0 < 1000*H from Nat.mul_pos (by decide) D.dim_pos)
def energy (m : onset H ≤ M) (l : 1940400 ≤ log H) :=
  (D.slice l).energy D.cut D.dim_pos l (D.Z_pos m)
theorem relative_all (m : onset H ≤ M) (l : 1940400 ≤ log H) :
    let E := D.energy m l
    ∀ R ∈ [E.I,E.J,E.K], exp (-((H:ℝ)^10)) ≤ R * (log (scale M))^H / scale M := by
  have t := (D.slice l).energy_floor D.cut D.large D.size D.dim_pos l (D.Z_pos m)
  intro E R g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  apply D.relative m
  rcases g with rfl|rfl|rfl
  · exact t.1
  · exact t.2.1
  · exact t.2.2
end
end Explicit.Design
