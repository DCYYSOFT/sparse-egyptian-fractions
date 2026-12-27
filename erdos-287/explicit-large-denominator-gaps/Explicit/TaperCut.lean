import Explicit.MoveCost
namespace Explicit.Perron
open Finset Real
noncomputable section
variable {η X : ℝ} {a : ℕ → ℂ}

def segment (a : ℕ → ℂ) (X : ℝ) := ∑ n ∈ Ioc 0 ⌊exp X⌋₊, a n

theorem taper_between (u : 0 ≤ η) (x : ℝ) : 0 ≤ taper η x ∧ taper η x ≤ η :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (le_max_left _ _)) u⟩

theorem taper_cut (h : a 0 = 0) (u : 0 ≤ η) :
    weighted a η X = segment a X * (η:ℂ) +
      ∑ n ∈ Ioc ⌊exp X⌋₊ ⌊exp (X+η)⌋₊, a n * (taper η (log n-X):ℂ) := by
  have v : ⌊exp X⌋₊ ≤ ⌊exp (X+η)⌋₊ := Nat.floor_mono (exp_le_exp.mpr (by linarith))
  rw [weighted,tsum_eq_sum (s := Ioc 0 ⌊exp (X+η)⌋₊),← sum_Ioc_consecutive _ (Nat.zero_le _) v,
    segment,sum_mul]
  · congr 1
    apply sum_congr rfl
    intro n m
    obtain ⟨i,j⟩ := mem_Ioc.mp m
    have w := (log_le_iff_le_exp (by positivity : (0:ℝ)<n)).mpr
      ((Nat.le_floor_iff (exp_pos _).le).mp j)
    rw [taper,max_eq_left (sub_nonpos.mpr w),sub_zero,max_eq_left u]
  · intro n m
    by_cases e : n = 0
    · simp [e,h]
    have w : exp (X+η) < n := (Nat.floor_lt (exp_pos _).le).mp
      (lt_of_not_ge fun j => m (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero e,j⟩))
    have b := (lt_log_iff_exp_lt (by positivity : (0:ℝ)<n)).mpr w
    rw [taper,max_eq_right (show η-max 0 (log n-X) ≤ 0 by linarith [le_max_right 0 (log n-X)]),
      Complex.ofReal_zero,mul_zero]
end
end Explicit.Perron
