import LargeGaps.Subpower
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
namespace LargeGaps
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def Rough (N : ℕ) (u : ℝ) (n : ℕ) := ∀ p ∈ n.primeFactors, (N:ℝ)^u < p

theorem rough_size {N n : ℕ} {u : ℝ} (np : 1 < N) (up : 0 < u) (p : 0 < n)
    (small : n ≤ N^2) (h : Rough N u n) : (n.primeFactors.card:ℝ) ≤ 2/u := by
  have one : 1 < (N:ℝ) := by exact_mod_cast np
  have a : ((N:ℝ)^u)^n.primeFactors.card ≤ (N:ℝ)^2 := by
    calc
      _ = ∏ _ ∈ n.primeFactors, (N:ℝ)^u := (prod_const _).symm
      _ ≤ ∏ j ∈ n.primeFactors, (j:ℝ) :=
        prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => (h j hj).le)
      _ ≤ _ := by rw [← Nat.cast_prod]; exact_mod_cast (Nat.le_of_dvd p (Nat.prod_primeFactors_dvd n)).trans small
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (N:ℝ))] at a
  rw [le_div_iff₀' up]
  by_contra! bad
  have t := Real.rpow_lt_rpow_of_exponent_lt one bad
  norm_num at t
  exact (not_lt.mpr a) t

theorem sf_count (n : ℕ) (p : 0 < n) (S : Finset ℕ)
    (d : ∀ a ∈ S, a ∣ n) (sf : ∀ a ∈ S, Squarefree a) :
    S.card ≤ 2^n.primeFactors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn Nat.primeFactors
  · exact fun a ha => mem_powerset.mpr (Nat.primeFactors_mono (d a ha) p.ne')
  · intro a ha b hb eq
    rw [← Nat.prod_primeFactors_of_squarefree (sf a ha),
      ← Nat.prod_primeFactors_of_squarefree (sf b hb),eq]

noncomputable def sieveValue (N n : ℕ) (v : ℝ → ℝ) :=
  ∑ d ∈ n.divisors, (μ d : ℝ) * v (Real.log d / Real.log N)

theorem rough_bound {N n : ℕ} {u : ℝ} (np : 1 < N) (up : 0 < u) (p : 0 < n)
    (small : n ≤ N^2) (h : Rough N u n) (v : ℝ → ℝ) (hv : ∀ x, 0 ≤ x → |v x| ≤ 1) :
    sieveValue N n v ^ 2 ≤ (4:ℝ)^((2:ℝ)/u) := by
  classical
  let S := n.divisors.filter Squarefree
  have e : sieveValue N n v = ∑ d ∈ S, (μ d : ℝ) * v (Real.log d / Real.log N) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd bad
    have ns : ¬ Squarefree d := fun a => bad (mem_filter.mpr ⟨hd,a⟩)
    simp [moebius_eq_zero_of_not_squarefree ns]
  have c := sf_count n p S (fun _ ha => Nat.dvd_of_mem_divisors (mem_filter.mp ha).1)
    (fun _ ha => (mem_filter.mp ha).2)
  have b : |sieveValue N n v| ≤ (2:ℝ)^n.primeFactors.card := by
    rw [e]
    apply (abs_sum_le_sum_abs _ _).trans
    have le (d) (hd : d ∈ S) : |(μ d : ℝ) * v (Real.log d / Real.log N)| ≤ 1 := by
      have a : 1 ≤ d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
      rw [abs_mul,← Int.cast_abs,abs_moebius_eq_one_of_squarefree (mem_filter.mp hd).2,
        Int.cast_one,one_mul]
      exact hv _ (div_nonneg (Real.log_nonneg (by exact_mod_cast a))
        (Real.log_nonneg (by exact_mod_cast np.le)))
    apply (sum_le_sum le).trans
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast c
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) b 2).trans
  rw [← pow_mul,mul_comm, pow_mul,show (2:ℝ)^2 = 4 by norm_num,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (rough_size np up p small h)
end LargeGaps
