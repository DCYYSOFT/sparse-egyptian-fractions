import Explicit.BoxLimit
namespace Explicit.Design
open Geometry Real Products Distribution
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

def common (m : onset H ≤ M) (a : Label k) :=
  D.primeFactor a (scale M)*D.primeMain l (D.oneOrder a) (scale M) /
    (log (scale M)*(D.energy m l).J)

theorem common_close (m : onset H ≤ M) (a : Label k) :
    |D.common l m a-1| ≤ 1/10^18 := by
  have w : 0 < D.primeFactor a (scale M) := by
    have s := D.S.slope_pos a
    have z := Nat.totient_pos.mpr (D.base_pos a)
    have r := (exp_pos _).trans D.endpoints.1
    have v := (exp_pos _).trans (onset_lower m)
    unfold primeFactor
    positivity
  have t := mul_le_mul_of_nonneg_left (D.prime_estimate l (D.oneOrder a) m) w.le
  rw [mul_left_comm,← abs_of_pos w,← abs_mul,mul_sub,abs_of_pos w,
    ← mul_assoc (D.primeFactor _ _) (D.multiplierAt _ _),D.prime_scale a m] at t
  let X := log (scale M)*(D.energy m l).J
  have u : 0 < X := mul_pos (D.log_pos_scale m) (D.actual l m).S.jp
  have e : 10^20 * |D.primeFactor a (scale M)*D.primeMain l (D.oneOrder a) (scale M)
      - omitRatio p*X| ≤ omitRatio p*X := by
    unfold X
    rw [D.J_eq l m]
    simpa only [mul_assoc] using t
  have j : 10^20*|D.common l m a-omitRatio p| ≤ omitRatio p := by
    unfold common
    rw [div_sub' u.ne',mul_comm X (omitRatio p),abs_div,abs_of_pos u,← mul_div_assoc,div_le_iff₀ u]
    exact e
  refine (abs_sub_le _ (omitRatio p) _).trans ?_
  linarith only [j,D.omit_bound l,(abs_le.mp (D.omit_bound l)).2]

theorem common_bound (m : onset H ≤ M) (a : Label k) : |D.common l m a| ≤ 2 := by
  have h := abs_le.mp (D.common_close l m a)
  exact abs_le.mpr (by constructor <;> linarith)
end
end Explicit.Design
