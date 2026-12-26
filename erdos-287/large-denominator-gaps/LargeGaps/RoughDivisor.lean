import LargeGaps.Rough
namespace LargeGaps
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

theorem rough_divisor {N n d : ℕ} {u : ℝ} (p : 0 < n) (h : Rough N u n)
    (dvd : d ∣ n) (small : (d:ℝ) ≤ (N:ℝ)^u) : d = 1 := by
  by_contra bad
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd bad
  have a := h q (hq.mem_primeFactors (hd.trans dvd) p.ne')
  exact (not_lt.mpr ((Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos dvd p) hd)).trans
    small)) a

theorem log_cut {N d : ℕ} {u : ℝ} (np : 1 < N) (dp : 0 < d)
    (cut : Real.log d / Real.log N ≤ u) : (d:ℝ) ≤ (N:ℝ)^u := by
  have p : 1 < (N:ℝ) := by exact_mod_cast np
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow (by linarith)]
  exact (div_le_iff₀ (Real.log_pos p)).mp cut

theorem sieve_one {N n : ℕ} {u : ℝ} (np : 1 < N) (p : 0 < n) (h : Rough N u n)
    (v : ℝ → ℝ) (v0 : v 0 = 1) (cut : ∀ x, u < x → v x = 0) : sieveValue N n v = 1 := by
  unfold sieveValue
  rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,p.ne'⟩)]
  · simp [v0]
  · intro d hd bad
    have big : u < Real.log d/Real.log N := lt_of_not_ge (fun le =>
      bad (rough_divisor p h (Nat.dvd_of_mem_divisors hd)
        (log_cut np (Nat.pos_of_mem_divisors hd) le)))
    rw [cut _ big,mul_zero]

theorem prime_rough {N n : ℕ} {u : ℝ} (prime : n.Prime) (large : (N:ℝ)^u < n) :
    Rough N u n := by
  intro p hp
  have eq := Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) prime
  rwa [eq.mp (Nat.dvd_of_mem_primeFactors hp)]
end LargeGaps
