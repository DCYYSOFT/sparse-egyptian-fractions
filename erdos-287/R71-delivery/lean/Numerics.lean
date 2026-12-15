import Grouping
import Mathlib.Analysis.Complex.ExponentialBounds
open Finset Real
namespace E287

theorem split_exponents {ι : Type*} (q ξ : ℝ) (_hq : 0 ≤ q) (hu : q ≤ 2*(131/250000))
    (hx : 1/2-q-1/20000000000 ≤ ξ) (hb : ξ ≤ 5417/10000)
    (s : Finset ι) (w : ι → ℝ) (hn : ∀ i ∈ s, 0 ≤ w i) (ht : ∑ i ∈ s, w i = 1) :
    let σ := 2891/10000+(ξ-(1/2-q-1/20000000000))/3
    (∃ i ∈ s, σ ≤ w i) ∨
    ∃ t ⊆ s, 1-3*σ ≤ ∑ i ∈ t, w i ∧ ∑ i ∈ t, w i ≤ 1/4 := by
  intro σ
  exact sharp_grouping σ (by unfold σ; linarith) (by unfold σ; linarith) s w hn ht

/-- Elimination at the joint high-capacity corner. E is four times the Type I loss. -/
theorem joint_loss (δ b τ σ : ℝ) :
    let q := 2*δ
    let R := b-σ+3*q+τ
    let S := b-R
    let E := 5*q+4*R+S-1-σ+7/32*(2*S+2*R-(2-1/16)*(q+2*R))
    let n := 1-3*σ
    let r := b-n+τ
    let s := b-r
    let d := (4*q+2*(n-s)+2*q+2*r+s-(1-n)-n)/2
    256*(E+(2/3)*(4-2*(7/32)*(2-1/16))*d) =
      8877*δ+1457*b+1358*τ-794 := by dsimp; ring

theorem row_checks :
    let δ : ℝ := 131/250000
    let b : ℝ := 5417/10000
    let bs : ℝ := 541698/1000000
    let τ : ℝ := 1/20000000000
    794-(8877*δ+1457*b+1358*τ) = 915519321/10^10 ∧
    bs+4*δ^2 = 541699098304/10^12 ∧ bs+4*δ^2 < b ∧
    4*δ^2+1/10^8 < (bs+4*δ^2)/2 ∧
    (1-1/16:ℝ)*(1-7/32) = 375/512 ∧
    (1-1/16:ℝ)+(7/32)*(7/32+1/16*(1-7/32)) = 1-65/16384 ∧
    (70:ℝ)*(100+20*1100)/10^20 < 2/10^14 ∧
    2 < 4*(bs-1/10^7) ∧ 4*(bs-1/10^7) < 3 ∧
    (1/(bs-1/10^7)+2/10^14)/(1-8/10^10)-1/bs < 2/10^6 ∧
    (2/bs+8/10^6)*(1+1/10^8)^2*(1+1/10^6) < 2/bs+3/10^4 := by norm_num

theorem endpoint_checks :
    (6997/1000:ℝ)/(190001/10000) > 1/exp 1+1/10^5 ∧
    (6999/1000+1/10^4:ℝ)/(7-1/10^4) < 1 := by
  constructor
  · linarith only [(div_lt_div_of_pos_left (by norm_num : (0:ℝ)<1)
      (by norm_num) exp_one_gt_d9)]
  · norm_num

theorem log_forms {n k : ℕ} (hn : 3350000 ≤ n) (hk : k = 26 * 2^n) :
    2322043 < log (k:ℝ) := by
  rw [hk, Nat.cast_mul,Nat.cast_pow]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have t : (3350000:ℝ) ≤ n := by exact_mod_cast hn
  have r := mul_le_mul t log_two_gt_d9.le (by norm_num) (by positivity)
  linarith only [r,Real.log_pos (show (1:ℝ) < 26 by norm_num)]

theorem tensor_checks {k : ℝ} (hk : 1 < k) (hl : 2322043 < log k) :
    let h := (99/100)*(131/250000)/(k*log k)
    let T := k*h*(log k)^2/(1-1/k)
    120450/100 < T ∧ (198/log k)^2 < 7272/10^12 ∧ 4*k*h < (5/1000)*(131/250000) := by
  have pk : 0 < k := by linarith
  have pl : 0 < log k := by linarith
  have pc : 0 < 1-1/k := by linarith [(div_lt_iff₀ pk).mpr (show (1:ℝ) < 1*k by linarith)]
  intro h T
  have eq : k*h = 99/100*(131/250000)/log k := by unfold h; field_simp
  refine ⟨?_,?_,?_⟩
  · unfold T
    rw [eq,lt_div_iff₀ pc]
    have e : 99/100*(131/250000)/log k * log k ^ 2 = 99/100*(131/250000)*log k := by
      field_simp
    rw [e]
    linarith only [hl,show 0 < 1/k by positivity]
  · rw [div_pow,div_lt_iff₀ (by positivity)]
    nlinarith only [mul_self_le_mul_self (by norm_num) hl.le]
  · rw [mul_assoc,eq,← mul_div_assoc,div_lt_iff₀ pl]
    linarith only [hl]
end E287
