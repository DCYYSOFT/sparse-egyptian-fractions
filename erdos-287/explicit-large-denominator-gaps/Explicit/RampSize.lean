import Explicit.RampBound
namespace Explicit.Mark
open Real Finset LargeGaps
noncomputable section
variable {j N F : ℕ} {u : ℝ}

theorem ramp_lipschitz (p : 0 < j) (h : 1/101 ≤ u-eps) (x y : ℝ) :
    |ramp j u x-ramp j u y| ≤ 101*|x-y| := by
  have t := ramp_one_sided p h y x
  rw [abs_sub_comm y x] at t
  exact abs_le.mpr ⟨by linarith,ramp_one_sided p h x y⟩

theorem ramp_support (i : Entry) : 1/101 ≤ z i-eps ∧ 1/101 ≤ s i-eps := by
  have t : (10000000:ℝ) ≤ second i := by exact_mod_cast (intervals i).1
  have g := (supported i).2.1
  have a : 1/101 ≤ z i-eps := by unfold z eps;linarith
  exact ⟨a,by linarith⟩

theorem sieve_abs (p : 0 < j) (h : eps < u) (a : 0 < F) (N : ℕ) :
    |sieve j N F u| ≤ 2^F.primeFactors.card := by
  classical
  let S := F.divisors.filter Squarefree
  have c := sf_count F a S (fun _ i => Nat.dvd_of_mem_divisors (mem_filter.mp i).1)
    (fun _ i => (mem_filter.mp i).2)
  have e : sieve j N F u = ∑ d ∈ S, (ArithmeticFunction.moebius d:ℝ)*ramp j u (coord N d) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d i b
    have y : ¬ Squarefree d := fun t => b (mem_filter.mpr ⟨i,t⟩)
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree y]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_)
  · intro d i
    have r := ramp_range p h (show 0 ≤ coord N d from div_nonneg (log_natCast_nonneg _)
      (log_natCast_nonneg _))
    rw [abs_mul,← Int.cast_abs,ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (mem_filter.mp i).2,Int.cast_one,one_mul,abs_of_nonneg r.1]
    exact r.2
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast c

theorem mark_abs (N F : ℕ) (i : Entry) : |marks N F i| ≤ 1+F.primeFactors.card := by
  unfold marks
  split
  · rw [abs_one]; exact le_add_of_nonneg_right (by positivity)
  · rw [abs_of_nonneg (by positivity)]
    exact (Nat.cast_le.mpr (show count N F i ≤ F.primeFactors.card from
      card_le_card (filter_subset _ _))).trans (le_add_of_nonneg_left zero_le_one)
end
end Explicit.Mark
