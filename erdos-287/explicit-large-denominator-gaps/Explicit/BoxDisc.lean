import Explicit.RegularZeta
namespace Explicit.Distribution
open Real Metric
noncomputable section
variable {B : ℝ} {c z : ℂ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

structure Center (B : ℝ) (c : ℂ) : Prop where
  large : 1000 ≤ B
  axis : c.re = 2
  size : ‖c‖ + 4 ≤ exp (6*B)

theorem Center.region (a : Center B c) (h : z ∈ closedBall c (3/2)) :
    1/8 < z.re ∧ ‖z‖ + 1 ≤ exp (6*B) := by
  rw [mem_closedBall,dist_eq_norm] at h
  have v := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  rw [Complex.sub_re,a.axis] at v
  exact ⟨by linarith,by linarith [a.size,norm_sub_norm_le z c]⟩

theorem Center.cost (a : Center B c) {v w : ℝ} (t : v ≤ exp (6*B)*(16*exp (8*B))) (r : 1/4 ≤ w) :
    v < exp (30*B)*w := by
  apply t.trans_lt
  rw [mul_left_comm,← exp_add,show 30*B = 6*B+8*B+16*B by ring,exp_add _ (16*B),mul_assoc, mul_comm (16:ℝ)]
  apply mul_lt_mul_of_pos_left _ (exp_pos _)
  have p : 1000 ≤ B := a.large
  have u := add_one_le_exp (16*B)
  nlinarith [exp_pos (6*B+8*B),mul_le_mul_of_nonneg_left r (exp_pos (16*B)).le]

theorem char_disc (a : Center B c) (b : (q:ℝ) ≤ exp (8*B)) (u : χ ≠ 1) :
    LocalDisc χ.LFunction c (30*B) where
  diff := fun s _ => (χ.differentiableAt_LFunction s (.inr u)).differentiableWithinAt
  bound z h := by
    obtain ⟨i,j⟩ := a.region h
    exact a.cost ((l_disc u i).trans (by gcongr;linarith)) (center_value χ a.axis)
  right z _ t := χ.LFunction_ne_zero_of_one_le_re (.inl u) t.le

theorem regular_nonzero (t : 1 < z.re) : regularZeta z ≠ 0 := by
  have p : z ≠ 1 := by rintro rfl;simp at t
  rw [(regular_eq p).self_of_nhds]
  exact mul_ne_zero (sub_ne_zero.mpr p) (riemannZeta_ne_zero_of_one_le_re t.le)

theorem zeta_center (e : c.re = 2) : 1/4 ≤ ‖regularZeta c‖ := by
  have p : c ≠ 1 := by rintro rfl;norm_num at e
  have a := center_value (1 : DirichletCharacter ℂ 1) e
  rw [DirichletCharacter.LFunction_modOne_eq] at a
  rw [(regular_eq p).self_of_nhds]
  dsimp only
  rw [norm_mul]
  refine a.trans (le_mul_of_one_le_left (norm_nonneg _) ?_)
  have g := Complex.re_le_norm (c-1)
  rw [Complex.sub_re,e,Complex.one_re] at g
  linarith
end
end Explicit.Distribution
