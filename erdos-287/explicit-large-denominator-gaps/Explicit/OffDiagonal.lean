import Explicit.Assembly
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*} (P : Probability Ω) {k : ℕ}
def control (a : Entry) := a ≠ 0 ∧ a ≠ 2
theorem only_control {a : Entry} (j : Freq) (h : ¬control a) : controlWeights j a = 0 := by
  unfold control at h
  push Not at h
  have t : a = 0 ∨ a = 2 := or_iff_not_imp_left.mpr h
  rcases t with rfl|rfl <;> unfold controlWeights lifted row <;> split <;> norm_num [ctrl0,ctrl3]

def off (P : Probability Ω) (k : ℕ) (X Y : Ω → ℝ) := (k:ℝ)^2 * P.cov X Y

theorem off_symm (X Y : Ω → ℝ) : off P k X Y = off P k Y X := by
  rw [off,off,P.cov_comm]

theorem off_sub (X Y Z : Ω → ℝ) : off P k X (fun n => Y n - Z n) =
    off P k X Y - off P k X Z := by
  simp only [off,Probability.cov,mul_sub,P.sub]
  ring

theorem off_linear {X : Ω → ℝ} {Y : Entry → Ω → ℝ} {e : ℝ} {w : Entry → ℝ}
    (h : ∀ i, w i ≠ 0 → |off P k X (Y i)| ≤ e) :
    |off P k X (combine w Y)| ≤ (∑ i, |w i|)*e := by
  rw [off,P.cov_linear,mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases a : w i = 0
  · simp [a]
  rw [mul_left_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i a) (abs_nonneg _)

theorem off_ctrl {X : Ω → ℝ} {Y : Entry → Ω → ℝ}
    (h : ∀ i, control i → |off P k X (Y i)| ≤ 0.0000000001) (j : Freq) :
    |off P k X (combine (controlWeights j) Y)| ≤ 0.00000000033 := by
  refine (off_linear P (e := 0.0000000001) ?_).trans ?_
  · intro i m
    exact h i (by by_contra u;exact m (only_control j u))
  · linarith [norm_control j]
end
end Explicit
