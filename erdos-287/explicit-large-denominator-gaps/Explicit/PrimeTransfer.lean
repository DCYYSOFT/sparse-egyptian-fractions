import Explicit.LogPrime
namespace Explicit.Design
open Geometry Finset Real
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

theorem low_arith {L J X Y Z t : ℝ} (u : 0 < L) (v : 0 < J)
    (a : 10^20*|Y-L*X| ≤ L*X) (b : 10^18*|Y-Z| ≤ L*J)
    (c : 10^20*|Z-t*(L*J)| ≤ t*(L*J)) (d : |t-1| ≤ 1/10^20) :
    |X/J-1| ≤ 0.000000000000001 := by
  have e := mul_le_mul_of_nonneg_right d (mul_pos u v).le
  rw [← abs_of_pos (mul_pos u v),← abs_mul] at e
  rw [abs_of_pos (mul_pos u v)] at e
  rw [abs_le] at e
  have g {A B : ℝ} (x : 0 < A) {C : ℝ} (h : A*|B| ≤ C) :
      -C ≤ A*B ∧ A*B ≤ C := by
    rw [← abs_of_pos x,← abs_mul,abs_le] at h
    exact h
  obtain ⟨a₁,a₂⟩ := g (by norm_num) a
  obtain ⟨b₁,b₂⟩ := g (by norm_num) b
  obtain ⟨c₁,c₂⟩ := g (by norm_num) c
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ v,div_le_iff₀ v]
  constructor <;> apply le_of_mul_le_mul_left _ u <;> linarith only [a₁,a₂,b₁,b₂,c₁,c₂,e,mul_pos u v]

theorem low_transfer (m : onset H ≤ M) (a : Label k)
    (b : 10^18 * |D.primeLog l (scale M) a -
        D.primeFactor a (scale M)*D.primeMain l (D.oneOrder a) (scale M)| ≤
      log (scale M)*(D.energy m l).J) :
    |(D.weights l (scale M)).raw (indicator D a)/(D.energy m l).J-1| ≤ 0.000000000000001 := by
  have w : 0 < D.primeFactor a (scale M) := by
    have s := D.S.slope_pos a
    have z := Nat.totient_pos.mpr (D.base_pos a)
    have r := (exp_pos _).trans D.endpoints.1
    have v := (exp_pos _).trans (onset_lower m)
    unfold primeFactor
    positivity
  refine low_arith (D.log_pos_scale m) (D.actual l m).S.jp (D.log_sandwich l m a) b ?_ (D.omit_bound l)
  have t := mul_le_mul_of_nonneg_left (D.prime_estimate l (D.oneOrder a) m) w.le
  rw [mul_left_comm,← abs_of_pos w,← abs_mul,mul_sub,abs_of_pos w,
    ← mul_assoc (D.primeFactor _ _) (D.multiplierAt _ _),D.prime_scale a m] at t
  rw [D.J_eq l m]
  simpa only [mul_assoc] using t
end
end Explicit.Design
