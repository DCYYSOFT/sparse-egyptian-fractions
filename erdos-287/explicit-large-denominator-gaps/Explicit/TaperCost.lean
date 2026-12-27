import Explicit.TaperCut
namespace Explicit.Perron
open Finset Real
noncomputable section
variable {B X η : ℝ} {a : ℕ → ℂ}

theorem taper_error (h : a 0 = 0) (u : 0 < η) (v : η ≤ 1/10) (x : 10 ≤ X)
    (g : ∀ n : ℕ, ‖a n‖ ≤ log n + 1) :
    ‖segment a X‖ ≤ ‖weighted a η X‖ / η + (2*exp X*η+1)*(X+2) := by
  let S := Ioc ⌊exp X⌋₊ ⌊exp (X+η)⌋₊
  have e : (S.card:ℝ) ≤ 2*exp X*η+1 := by
    have r := Nat.floor_mono (exp_le_exp.mpr (show X ≤ X+η by linarith))
    have b := Nat.floor_le (exp_pos (X+η)).le
    rw [exp_add] at b
    have d : exp η ≤ 1+2*η := by
      have j := add_one_le_exp (-η)
      rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at j
      nlinarith [mul_le_mul_of_nonneg_left v (exp_pos η).le]
    unfold S
    rw [Nat.card_Ioc,Nat.cast_sub r,exp_add]
    linarith [Nat.lt_floor_add_one (exp X),mul_le_mul_of_nonneg_left d (exp_pos X).le]
  let W := fun n : ℕ => a n * (taper η (log n-X):ℂ)
  have t : ‖∑ n ∈ S, W n‖ ≤ (2*exp X*η+1)*(X+2)*η := by
    rw [mul_assoc]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right e
      (by positivity : 0 ≤ (X+2)*η)))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro n m
    obtain ⟨i,j⟩ := mem_Ioc.mp m
    have p : 0 < n := Nat.zero_lt_of_lt i
    have z := (log_le_iff_le_exp (by positivity : (0:ℝ)<n)).mpr
      ((Nat.le_floor_iff (exp_pos _).le).mp j)
    unfold W
    rw [norm_mul,Complex.norm_of_nonneg (taper_between u.le _).1]
    exact mul_le_mul (by linarith [g n]) (taper_between u.le _).2
      (taper_between u.le _).1 (by linarith)
  have a1 := norm_sub_le (weighted a η X) (∑ n ∈ S, W n)
  have w : weighted a η X - ∑ n ∈ S, W n = segment a X * (η:ℂ) :=
    sub_eq_of_eq_add (taper_cut h u.le)
  rw [w,norm_mul,Complex.norm_of_nonneg u.le] at a1
  rw [← sub_le_iff_le_add,le_div_iff₀ u]
  linarith only [a1,t]
end
end Explicit.Perron
