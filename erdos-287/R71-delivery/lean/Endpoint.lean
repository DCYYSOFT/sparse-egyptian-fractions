import Scale
open Real
namespace E287

/-- Endpoints in the original variables. The upper bound on W also covers the product
of a subset of the integers up to U times a divisor of D. -/
theorem endpoint_scale {P M k : ℕ} (hp : 100 ≤ P) (hk : k ≤ P) (pk : 0 < k)
    (hm : tower P ≤ M) {S D A W c : ℝ}
    (hs : 1 ≤ S) (sd : S ≤ D) (bd : D ≤ 2^(P^2))
    (ha : 1 ≤ A) (ad : A ≤ D) (hw : 1 ≤ W)
    (bw : W ≤ D*((2:ℝ)^(2*P))^(2^(2*P) : ℕ))
    (lc : 6997/1000 ≤ c) (uc : c ≤ 6999/1000) :
    let N := S*M/D
    let x := 1+c*A*N
    let L := log M
    let F := A*W
    L/2 ≤ log N ∧ log N ≤ L ∧ L/2 ≤ log x ∧ log x ≤ 2*L ∧
    (2:ℝ)^(4096*P-3) ≤ log x/2 ∧
    2^(P+4)*log (10^100*F*k*(2+log x/2)) ≤ exp (log (log x/2)/1000) := by
  intro N x L F
  have pd : 0 < D := by linarith
  have ps : 0 < S := by linarith
  have pa : 0 < A := by linarith
  have pm : 0 < M := lt_of_lt_of_le (by unfold tower; positivity) hm
  have pm' : (0:ℝ) < M := by positivity
  have pd' : 1 ≤ D := hs.trans sd
  have pn : 0 < N := by unfold N; positivity
  have pf : 0 < F := mul_pos pa (by linarith)
  have b1 := (tower_margin hp hm).1
  have b2 : (2:ℝ)^(2*P)*4 ≤ L := by
    apply le_trans _ b1
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have tp := polynomial_margin hp
  have ph : (100:ℝ) ≤ P := by exact_mod_cast hp
  have sq : (P:ℝ)^2 ≤ 2^(2*P) := by
    rw [mul_comm 2 P,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hd := log_le_log pd bd
  rw [Real.log_pow,Nat.cast_pow] at hd
  have hD : log D + 40 ≤ L/2 := by
    nlinarith only [ph,b2,sq,hd,mul_le_mul_of_nonneg_left log_two_lt_d9.le (sq_nonneg (P:ℝ))]
  have ll : 0 ≤ L := by linarith [Real.log_nonneg pd']
  have hN : log N = log S + L - log D := by
    unfold N L
    rw [Real.log_div (by positivity) pd.ne',Real.log_mul ps.ne' pm'.ne']
  have ln : L/2 ≤ log N := by linarith [Real.log_nonneg hs]
  have un : log N ≤ L := by linarith [log_le_log ps sd]
  have n1 : 1 ≤ N := by
    rw [← Real.log_le_log_iff (by norm_num) pn,Real.log_one]; linarith
  have a : N ≤ x := by
    have g : 1 ≤ c*A := one_le_mul_of_one_le_of_one_le (by linarith) ha
    unfold x
    linarith [mul_le_mul_of_nonneg_right g pn.le]
  have b : x ≤ 40*D*N := by
    unfold x
    have cc := mul_le_mul uc ad pa.le (by norm_num)
    have gg := one_le_mul_of_one_le_of_one_le pd' n1
    linarith only [gg,mul_le_mul_of_nonneg_right cc pn.le]
  have lx := ln.trans (log_le_log pn a)
  have ux := log_le_log (pn.trans_le a) b
  rw [Real.log_mul (by positivity) pn.ne',Real.log_mul (by norm_num) pd.ne'] at ux
  have ux' : log x ≤ 2*L := by
    linarith only [ux,hD,un,ll,Real.log_le_sub_one_of_pos (show (0:ℝ) < 40 by norm_num)]
  have low : (2:ℝ)^(4096*P-3) ≤ log x/2 := by
    have e : (2:ℝ)^(4096*P-1) = 2^(4096*P-3)*2^2 := by
      rw [← pow_add]; congr 1; omega
    change (2:ℝ)^(4096*P-1) ≤ L at b1
    rw [e] at b1
    linarith
  refine ⟨ln,un,lx,ux',low,?_⟩
  have high : F ≤ D^2*((2:ℝ)^(2*P))^(2^(2*P) : ℕ) := by
    rw [pow_two, mul_assoc]
    exact mul_le_mul ad bw (by linarith) pd.le
  rw [Real.log_mul (by positivity) (by linarith : (2+log x/2:ℝ) ≠ 0)]
  exact dispersion_budget hp low (modulus_budget hp hk pk pd' bd pf high)

end E287
