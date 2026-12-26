import LargeGaps.Symmetry
import LargeGaps.WeightedBV
import LargeGaps.Rough
namespace LargeGaps
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def longMu (D : ℕ) : ArithmeticFunction ℝ := ((μ : ArithmeticFunction ℝ)-afCut D μ)*ζ
def longLambda (D : ℕ) := vonMangoldt - afCut D vonMangoldt

theorem longMu_value (D n : ℕ) : longMu D n =
    ∑ d ∈ n.divisors, if d ≤ D then (0:ℝ) else (μ d:ℝ) := by
  rw [longMu,coe_mul_zeta_apply]
  apply sum_congr rfl
  intro d _
  change (μ d:ℝ) - (if d ≤ D then (μ d:ℝ) else 0) = _
  split <;> simp

theorem longMu_short {D n : ℕ} (h : n ≤ D) : longMu D n = 0 := by
  rw [longMu_value]
  exact sum_eq_zero fun d hd => ite_eq_left ((Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans h)

theorem longLambda_value (D n : ℕ) :
    longLambda D n = if n ≤ D then 0 else vonMangoldt n := by
  change vonMangoldt n - (if n ≤ D then vonMangoldt n else 0) = _
  split <;> simp

theorem longMu_bound (D : ℕ) {n : ℕ} (p : 0 < n) :
    |longMu D n| ≤ (2:ℝ)^n.primeFactors.card := by
  classical
  let S := n.divisors.filter Squarefree
  have c := sf_count n p S (fun _ ha => Nat.dvd_of_mem_divisors (mem_filter.mp ha).1)
    (fun _ ha => (mem_filter.mp ha).2)
  let f := fun d => if d ≤ D then (0:ℝ) else (μ d:ℝ)
  have eq : longMu D n = ∑ d ∈ S, f d := by
    rw [longMu_value]
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd e
    have ns : ¬ Squarefree d := fun a => e (mem_filter.mpr ⟨hd,a⟩)
    simp [f,moebius_eq_zero_of_not_squarefree ns]
  rw [eq]
  apply (abs_sum_le_sum_abs _ _).trans
  have a (d : ℕ) (_ : d ∈ S) : |f d| ≤ 1 := by
    unfold f
    split
    · simp
    exact_mod_cast (abs_moebius_le_one (n := d))
  apply (sum_le_sum a).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast c

theorem longMu_square (D N : ℕ) :
    (∑ n ∈ Ioc 0 N, |longMu D n|^2) ≤ N*(1+Real.log N)^4 := by
  have e := log_moment N 3
  norm_num at e
  rw [show Ioc 0 N = Icc 1 N by ext; simp; omega]
  apply le_trans _ (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg N))
  rw [mul_sum]
  apply sum_le_sum
  intro n m
  obtain ⟨p,u⟩ := mem_Icc.mp m
  apply (pow_le_pow_left₀ (abs_nonneg _) (longMu_bound D p) 2).trans
  rw [← pow_mul,mul_comm n.primeFactors.card,pow_mul,show (2:ℝ)^2=4 by norm_num,
    ← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (N:ℝ)]
  gcongr
end
end LargeGaps
