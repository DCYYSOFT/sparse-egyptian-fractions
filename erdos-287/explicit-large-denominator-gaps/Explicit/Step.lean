import Explicit.Iterate
namespace Explicit.Smoothing
open Real
open scoped ContDiff
noncomputable section
variable {f : ℝ → ℝ} {d a b : ℝ} {n j : ℕ}

theorem smooth_bound (h : ContDiff ℝ ∞ f) (p : 0 < d) (g : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t : j ≤ n) (x : ℝ) : |iteratedDeriv j (smooth d f n) x| ≤ (2/d)^j := by
  induction j generalizing n x with
  | zero =>
    rw [iteratedDeriv_zero,pow_zero]
    obtain ⟨u,v⟩ := smooth_range h p n (x := x) (fun y _ => g y)
    rwa [abs_of_nonneg u]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [smooth,avg_formula (smooth_diff h d n),abs_div,abs_of_pos p,pow_succ]
      refine (div_le_div_of_nonneg_right (abs_sub _ _) p.le).trans ?_
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ p.le
      linarith [ih (show j ≤ n by omega) (x+d),ih (show j ≤ n by omega) x]

def seed (a b x : ℝ) := smoothTransition (2*(b-x)/(b-a))
def pitch (a b : ℝ) (n : ℕ) := (b-a)/(2*n)
def step (a b : ℝ) (n : ℕ) := smooth (pitch a b n) (seed a b) n

theorem seed_diff (a b : ℝ) : ContDiff ℝ ∞ (seed a b) := by
  unfold seed
  exact smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x => 2*(b-x)/(b-a)))

theorem step_diff (a b : ℝ) (n : ℕ) : ContDiff ℝ ∞ (step a b n) :=
  smooth_diff (seed_diff a b) _ _

theorem pitch_pos (h : a < b) (p : 0 < n) : 0 < pitch a b n := by
  unfold pitch
  have := sub_pos.mpr h
  positivity

theorem step_bounds (h : a < b) (p : 0 < n) (x : ℝ) :
    0 ≤ step a b n x ∧ step a b n x ≤ 1 :=
  smooth_range (seed_diff a b) (pitch_pos h p) n
    fun _ _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem step_deriv (h : a < b) (p : 0 < n) (t : j ≤ n) (x : ℝ) :
    |iteratedDeriv j (step a b n) x| ≤ (4*n/(b-a))^j := by
  have v : 2 / pitch a b n = 4*n/(b-a) := by
    unfold pitch
    rw [div_div_eq_mul_div]
    ring
  rw [← v]
  exact smooth_bound (seed_diff a b) (pitch_pos h p)
    (fun _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩) t _
end
end Explicit.Smoothing
