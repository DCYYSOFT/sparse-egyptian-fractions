import Explicit.PrimeScale
namespace Explicit.Design
open Geometry Finset Real
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

def thetaWeight (y : ℕ) : ℝ := if y.Prime then log y else 0
def primeLog (N : ℕ) (a : Label k) :=
  (D.weights l N).raw fun n => thetaWeight (D.F n a)

include D in
theorem log_margin (m : onset H ≤ M) (l' : 1940400 ≤ log H) :
    10^20*(H:ℝ)^6 ≤ log (scale M) := by
  have r : (10:ℝ)^5 ≤ H := by
    have g : (0:ℝ) < H := by exact_mod_cast D.dim_pos
    rw [← log_le_log_iff (by positivity) g,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  calc
    _ = ((10:ℝ)^5)^4*(H:ℝ)^6 := by ring
    _ ≤ (H:ℝ)^4*(H:ℝ)^6 := by gcongr
    _ ≤ _ := by linarith [log_room D.large m,pow_nonneg (Nat.cast_nonneg (α := ℝ) H) 10]

theorem log_sandwich (m : onset H ≤ M) (a : Label k) :
    let L := log (scale M)
    let X := (D.weights l (scale M)).raw (indicator D a)
    10^20 * |D.primeLog l (scale M) a - L*X| ≤ L*X := by
  intro L X
  unfold primeLog X Weights.raw
  rw [mul_sum,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 10^20)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro n t
  have u : n ∈ D.window (scale M) := (mem_filter.mp (show n ∈ D.grid (scale M) from t)).1
  have w := (D.weights l (scale M)).nn n t
  by_cases q : (D.F n a).Prime
  · simp only [thetaWeight,indicator,if_pos q,mul_one]
    rw [mul_comm L,← mul_sub,abs_mul,abs_of_nonneg w,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ w
    have y : (0:ℝ) < scale M := (exp_pos _).trans (onset_lower m)
    have lo := log_lt_log (mul_pos y (exp_pos _)) (D.image_lower u a)
    have hi := log_lt_log (by exact_mod_cast q.pos) (D.image_upper m u a)
    rw [log_mul y.ne' (exp_pos _).ne',log_exp] at lo hi
    refine le_trans ?_ (D.log_margin m l)
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by unfold L;constructor <;> linarith)) (by norm_num)
  · simp [thetaWeight,indicator,q]
end
end Explicit.Design
