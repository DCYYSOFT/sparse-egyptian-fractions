import LargeGaps.FourSum
import LargeGaps.Score
namespace LargeGaps
open Finset ArithmeticFunction
noncomputable section
variable {g m n N : ℕ} {r : ℝ}

def innerWeight (v : SmoothLine) (N d : ℕ) : ℂ :=
  ((moebius d:ℝ) * v.f (Real.log d/Real.log N) : ℝ)

theorem inner_norm (v : ShortWeight m g r) (hn : 1 < N) (d : ℕ) (hd : 1 ≤ d) :
    ‖innerWeight v.v N d‖ ≤ 1 := by
  have t := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have u := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  have h := v.range _ (div_nonneg u t.le)
  rw [innerWeight,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg h.1]
  exact (mul_le_of_le_one_left h.1 (by exact_mod_cast (abs_moebius_le_one (n := d)))).trans h.2

theorem inner_sieve (v : ShortWeight m g r) (hn : 1 < N) (np : 0 < n) :
    divisorSum ⌊(N:ℝ)^r⌋₊ (innerWeight v.v N) n = (sieveValue N n v.v.f:ℂ) := by
  rw [divisorSum,← sum_filter,sieveValue,Complex.ofReal_sum]
  apply sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,np.ne'⟩
  intro d hd no
  have dp := Nat.pos_of_mem_divisors hd
  have a : r ≤ Real.log d / Real.log N := le_of_not_gt fun b =>
    no (mem_filter.mpr ⟨mem_Icc.mpr ⟨dp,Nat.le_floor (log_cut hn dp b.le)⟩,Nat.dvd_of_mem_divisors hd⟩)
  rw [innerWeight,v.cut _ a,mul_zero,Complex.ofReal_zero]
end
end LargeGaps
