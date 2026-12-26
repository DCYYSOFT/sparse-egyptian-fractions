import LargeGaps.SieveSplit
namespace LargeGaps
open Finset ArithmeticFunction
noncomputable section
variable {p n : ℕ}

def awayDivisors (p n : ℕ) := (n.divisors.filter Squarefree).filter fun d => ¬p ∣ d

theorem split_divisors (hp : p.Prime) (m : p ∣ n) :
    ((n.divisors.filter Squarefree).filter fun d => p ∣ d) =
      (awayDivisors p n).image (fun d => p*d) := by
  ext d
  simp only [mem_filter,mem_image,awayDivisors,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨hd,ne⟩,sf⟩,⟨k,rfl⟩⟩
    have co := Nat.coprime_of_squarefree_mul sf
    exact ⟨k,⟨⟨⟨(dvd_mul_left _ _).trans hd,ne⟩,((Nat.squarefree_mul co).mp sf).2⟩,
      hp.coprime_iff_not_dvd.mp co⟩,rfl⟩
  rintro ⟨k,⟨⟨⟨hd,ne⟩,sf⟩,nd⟩,rfl⟩
  have co := hp.coprime_iff_not_dvd.mpr nd
  exact ⟨⟨⟨co.mul_dvd_of_dvd_of_dvd m hd,ne⟩,(Nat.squarefree_mul co).mpr
    ⟨hp.squarefree,sf⟩⟩,dvd_mul_right ..⟩

def difference (x : ℝ) (v : ℝ → ℝ) (t : ℝ) := v t - v (t+x)

theorem sieve_difference (hp : p.Prime) (m : p ∣ n) (N : ℕ) (v : ℝ → ℝ) :
    sieveValue N n v = ∑ d ∈ awayDivisors p n, (moebius d:ℝ) *
      difference (Real.log p / Real.log N) v (Real.log d / Real.log N) := by
  rw [← square_sieve,← sum_filter_add_sum_filter_not (n.divisors.filter Squarefree)
    (fun d => p ∣ d),split_divisors hp m,sum_image,add_comm]
  · unfold awayDivisors
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    have dp := Nat.pos_of_mem_divisors (mem_filter.mp (mem_filter.mp hd).1).1
    have pp := hp.pos
    have co := hp.coprime_iff_not_dvd.mpr (mem_filter.mp hd).2
    rw [isMultiplicative_moebius.map_mul_of_coprime co,moebius_apply_prime hp,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity),add_div,add_comm (Real.log p / _),difference]
    push_cast
    ring
  · intro d _ e _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
end
end LargeGaps
