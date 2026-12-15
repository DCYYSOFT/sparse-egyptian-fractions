import Instances
open Finset Real
namespace E287

noncomputable def lg (x : ℝ) := Real.log x / Real.log 2

theorem lg_two_pow (n : ℕ) : lg ((2^n : ℕ) : ℝ) = (n:ℝ) := by
  unfold lg
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_div_cancel_right₀ _
    (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne']

theorem tower_lg3 (P : ℕ) : lg (lg (lg (tower P))) = lg ((4096*P : ℕ):ℝ) := by
  rw [tower,lg_two_pow,lg_two_pow]

theorem scaled_lg3 (n a : ℕ) (ha : 0 < a) :
    lg (lg (lg (tower (scale (26*2^n) a)))) =
      3*(n:ℝ) + 89 + lg (10^6*26^3*(a:ℝ)^2/2^77) := by
  rw [tower_lg3]
  unfold lg scale
  push_cast
  have eq : (4096:ℝ)*(1000000*(26*2^n)^3*(a:ℝ)^2) =
      2^(3*n+89)*(10^6*26^3*(a:ℝ)^2/2^77) := by
    rw [pow_add,mul_comm 3 n,pow_mul]
    ring
  rw [eq,Real.log_mul (by positivity) (by positivity),Real.log_pow,add_div,
    mul_div_cancel_right₀ _ (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne']
  push_cast
  rfl

set_option maxHeartbeats 2000000 in
theorem decimal_fraction :
    let r : ℝ := 10^6*26^3*3350005^2/2^77
    384351/10^6 < lg r ∧ lg r < 384352/10^6 := by
  intro r
  let z := (90100627626192877269:ℝ)/385248532805545703125
  have eq : 1-z = r⁻¹ := by norm_num [z,r]
  have h := Real.abs_log_sub_add_sum_range_le (x:=z) (by norm_num [z]) 13
  rw [eq,Real.log_inv,abs_le] at h
  unfold z at h
  norm_num [sum_range_succ] at h
  have pos := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold lg
  rw [lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor
  · linarith only [h.2,log_two_lt_d9]
  · linarith only [h.1,log_two_gt_d9]

theorem decimal_tower_family (n : ℕ) :
    let x := lg (lg (lg (tower (scale (26*2^n) 3350005))))
    3*(n:ℝ)+89+384351/10^6 < x ∧ x < 3*(n:ℝ)+89+384352/10^6 := by
  dsimp only
  rw [scaled_lg3 _ _ (by decide),Nat.cast_ofNat]
  exact ⟨add_lt_add_right decimal_fraction.1 _, add_lt_add_right decimal_fraction.2 _⟩

/-- The decimal interval for the third iterated binary logarithm of the actual cutoff. -/
theorem decimal_cut :
    let x := lg (lg (lg (tower (scale (26*2^3350000) 3350005))))
    10050089384351/10^6 < x ∧ x < 10050089384352/10^6 := by
  intro x
  have lo : (10050089384351:ℝ)/10^6 = 3*((3350000:ℕ):ℝ)+89+384351/10^6 := by norm_num
  have hi : (10050089384352:ℝ)/10^6 = 3*((3350000:ℕ):ℝ)+89+384352/10^6 := by norm_num
  rw [lo,hi]
  exact decimal_tower_family 3350000

end E287
