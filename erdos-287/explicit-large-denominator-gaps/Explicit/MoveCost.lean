import Explicit.PerronRange
namespace Explicit.Perron.Scope
open Real Distribution
noncomputable section
variable {B X : ℝ} (s : Scope B X)
include s

theorem poly : 10^20 * B^4 ≤ exp (B/8) := by
  have a := s.pos
  have b : B/64 ≤ exp (B/64) := by linarith [add_one_le_exp (B/64)]
  have g := pow_le_pow_left₀ (by positivity) b 8
  rw [← exp_nat_mul,show (↑(8:ℕ):ℝ)*(B/64)=B/8 by push_cast;ring] at g
  refine le_trans ?_ g
  have j : 10^20*64^8 ≤ B^4 := by
    exact (by norm_num : (10:ℝ)^20*64^8 ≤ (10^100)^4).trans (pow_le_pow_left₀ (by norm_num) s.big _)
  rw [div_pow,le_div_iff₀ (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ B^4)]

theorem combined :
    exp (4*B)*exp (left B*X)*12*(2*exp (3*B)) +
    2*((exp (4*B)*exp (right X*X)*12/exp (3*B)^2)*(right X-left B)) +
    2*(exp (B/2)*exp (right X*X)*12/exp (3*B)) ≤ exp (X-7*B/4) := by
  let z := exp (X-2*B+1)
  have a : exp (4*B)*exp (left B*X)*exp (3*B) ≤ z := by
    unfold z
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith [s.shift_saving,s.big]
  have b : exp (4*B)*exp (right X*X)/exp (3*B)^2 = z := by
    unfold z
    rw [s.start,← exp_nat_mul,← exp_add,← exp_sub]
    push_cast;ring_nf
  have c : exp (B/2)*exp (right X*X)/exp (3*B) ≤ z := by
    unfold z
    rw [s.start,← exp_add,← exp_sub,exp_le_exp]
    linarith [s.big]
  have e : z*(right X-left B) ≤ z*2 :=
    mul_le_mul_of_nonneg_left (by linarith [s.R2,s.L]) (exp_pos _).le
  have w : 96*z ≤ exp (X-7*B/4) := by
    unfold z
    rw [show X-7*B/4 = B/4-1+(X-2*B+1) by ring,exp_add (B/4-1)]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (B/4-1),s.big]) (exp_pos _).le
  have r := congrArg (fun y => y*(right X-left B)) b
  simp only [div_eq_mul_inv] at c r w ⊢
  linarith only [a,c,e,w,r]

theorem moved {a : ℕ → ℂ} {F : ℂ → ℂ}
    (i : Summable (atom a (right X)))
    (w : ∀ t, (∑' n, atom a (atHeight (right X) t) n) = F (atHeight (right X) t))
    (d : ∀ z : ℂ, left B ≤ z.re → z.re ≤ right X → |z.im| ≤ exp (3*B) →
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ exp (4*B))
    (l : ∀ t : ℝ, ‖F (atHeight (right X) t)‖ ≤ exp (B/2)) :
    ‖weighted a (exp (-B)) X‖ ≤ exp (X-7*B/4) := by
  have j := s.L1.trans s.R.le
  exact (norm_formula (s.L.trans j) s.R2 (exp_pos _).le s.tiny i w).trans
    ((line_estimate s.L j s.R2 (exp_pos _).le s.tiny (by linarith [s.Xbig]) (exp_pos _)
      (exp_pos _).le (exp_pos _).le d (fun t _ => l t)).trans s.combined)
end
end Explicit.Perron.Scope
