import Numerics
open Real
namespace E287

def tower (P : ℕ) := (2:ℕ)^(2^(4096*P))

theorem polynomial_margin {P : ℕ} (hp : 100 ≤ P) :
    (10000:ℝ)*P ≤ 2^P := by
  induction P, hp using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    have he : (100:ℝ) ≤ n := by exact_mod_cast h
    rw [pow_succ]
    push_cast
    linarith

theorem tower_margin {P M : ℕ} (hp : 100 ≤ P) (hm : tower P ≤ M) :
    (2:ℝ)^(4096*P-1) ≤ log M ∧ 2000*(P:ℝ) ≤ log (log M) := by
  have h1 : (100:ℝ) ≤ P := by exact_mod_cast hp
  have h2 : (2:ℝ)^(2^(4096*P) : ℕ) ≤ M := by exact_mod_cast hm
  have hl := log_le_log (by positivity) h2
  rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat] at hl
  have eq : (2:ℝ)^(4096*P) = 2^(4096*P-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [eq] at hl
  have hh : (2:ℝ)^(4096*P-1) ≤ log M := by
    linarith only [hl,mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (show 0 ≤ (2:ℝ)^(4096*P-1) by positivity),show 0 ≤ (2:ℝ)^(4096*P-1) by positivity]
  refine ⟨hh, le_trans ?_ (log_le_log (by positivity) hh)⟩
  rw [Real.log_pow,Nat.cast_sub (by omega)]
  push_cast
  linarith only [h1,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (show (0:ℝ) ≤ 4096*P-1 by linarith)]

/-- An upper bound for the constant logarithm in the progression budget. -/
theorem modulus_budget {P k : ℕ} (hp : 100 ≤ P) (hk : k ≤ P) (pk : 0 < k)
    {D F : ℝ} (hd : 1 ≤ D) (bd : D ≤ 2^(P^2)) (hf : 0 < F)
    (bf : F ≤ D^2*((2:ℝ)^(2*P))^(2^(2*P) : ℕ)) :
    log (10^100 * F * k) ≤ (2:ℝ)^(3*P) := by
  have h1 : (100:ℝ) ≤ P := by exact_mod_cast hp
  have h2 : (k:ℝ) ≤ P := by exact_mod_cast hk
  have pD : 0 < D := by linarith
  have b1 := log_le_log pD bd
  have b2 := log_le_log hf bf
  rw [Real.log_pow,Nat.cast_pow] at b1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Nat.cast_pow] at b2
  push_cast at b2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hf.ne', Real.log_pow]
  push_cast
  have tp := polynomial_margin hp
  have sq : (P:ℝ)^2 ≤ 2^(2*P) := by
    rw [mul_comm 2 P,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have u : (100:ℝ) ≤ 2^(2*P) := by nlinarith only [sq,h1]
  have eq : (2:ℝ)^(3*P) = 2^(2*P)*2^P := by rw [← pow_add]; congr 1; omega
  rw [eq]
  linarith only [h1,h2,b1,b2,sq,u,log_le_sub_one_of_pos (show 0 < (k:ℝ) by positivity),
    log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (sq_nonneg (P:ℝ)),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (show 0 ≤ (2:ℝ)^(2*P)*P by positivity),
    mul_le_mul_of_nonneg_left tp (show 0 ≤ (2:ℝ)^(2*P) by positivity),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2:ℝ)^(2*P) by positivity),
    mul_le_mul_of_nonneg_right u (show 0 ≤ (P:ℝ) by positivity)]

/-- Continuous monotone extension from the lower scale, including the logarithmic term. -/
theorem dispersion_budget {P : ℕ} (hp : 100 ≤ P) {v C : ℝ}
    (hv : (2:ℝ)^(4096*P-3) ≤ v) (hc : C ≤ (2:ℝ)^(3*P)) :
    2^(P+4)*(C+log (2+v)) ≤ exp (log v/1000) := by
  let n := 4096*P-3
  have h1 : (100:ℝ) ≤ P := by exact_mod_cast hp
  have h2 : (n:ℝ) = 4096*(P:ℝ)-3 := by
    unfold n; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have pv : 2 ≤ v := by
    apply le_trans _ hv
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ 4096*P-3 by omega)
  have pl : 0 < v := by linarith
  have b1 := log_le_log (by positivity) hv
  rw [Real.log_pow] at b1
  let t := log v - n*log 2
  have pt : 0 ≤ t := sub_nonneg.mpr b1
  have tb : log v = n*log 2+t := by unfold t; ring
  have b2 := log_le_log (by positivity : 0 < 2+v) (show 2+v ≤ 2*v by linarith)
  rw [Real.log_mul (by norm_num) pl.ne'] at b2
  have hh := (polynomial_margin hp).trans (pow_le_pow_right₀ (by norm_num) (show P ≤ 3*P by omega))
  have cc : C+log (2+v) ≤ 2^(3*P)*(2+t/1000) := by
    linarith only [hc,tb,b2,hh,h1,h2,log_two_lt_d9,
      mul_le_mul_of_nonneg_left log_two_lt_d9.le (show 0 ≤ (n:ℝ) by positivity),
      mul_le_mul_of_nonneg_right (show (1000:ℝ) ≤ 2^(3*P) by linarith) pt]
  have ep : (2:ℝ)^(P+4+3*P+1) ≤ exp (n*log 2/1000) := by
    rw [← Real.exp_log (show 0 < (2:ℝ)^(P+4+3*P+1) by positivity), Real.exp_le_exp,
      Real.log_pow]
    push_cast
    exact (mul_le_mul_of_nonneg_right (show (P:ℝ)+4+3*P+1 ≤ (n:ℝ)/1000 by linarith)
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).le).trans_eq (by ring)
  have et : 2+t/1000 ≤ 2*exp (t/1000) := by linarith [add_one_le_exp (t/1000)]
  calc
    _ ≤ 2^(P+4)*(2^(3*P)*(2*exp (t/1000))) :=
      mul_le_mul_of_nonneg_left (cc.trans (mul_le_mul_of_nonneg_left et (by positivity))) (by positivity)
    _ = 2^(P+4+3*P+1)*exp (t/1000) := by rw [pow_succ _ (P+4+3*P),pow_add _ (P+4) (3*P)]; ring
    _ ≤ exp (n*log 2/1000) * exp (t/1000) := mul_le_mul_of_nonneg_right ep (by positivity)
    _ = _ := by rw [← Real.exp_add, ← add_div, ← tb]
end E287
