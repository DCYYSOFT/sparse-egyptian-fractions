import LargeGaps.UniformMean
namespace LargeGaps
open Finset
noncomputable section

theorem omega_power (B : ℝ) (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (B^n.primeFactors.card)^32 ≤ C^32*n := by
  let K := ⌈B^32⌉₊
  refine ⟨B^K,by positivity,?_⟩
  intro n hn
  let L := n.primeFactors.filter (· < K)
  let U := n.primeFactors.filter (fun p => ¬p < K)
  have c : L.card ≤ K :=
    (card_le_card (show L ⊆ range K from fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
  have d : (B^32)^U.card ≤ (n:ℝ) := by
    rw [← prod_const]
    apply le_trans _ (show (∏ p ∈ U, (p:ℝ)) ≤ n from by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hn ((prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd n)))
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro p hp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_gt (mem_filter.mp hp).2))
  have e : L.card+U.card = n.primeFactors.card := card_filter_add_card_filter_not _
  rw [← e,pow_add,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb c) _)
    (by rw [← pow_mul,mul_comm,pow_mul]; exact d) (by positivity) (by positivity)

def shellTop (j : ℕ) := ((2^j)^2)^16

theorem shell_power (j : ℕ) : shellTop j = (2^j)^32 := by
  rw [shellTop,← pow_mul]

theorem shell_bound {B C : ℝ} (hc : 0 < C)
    (u : ∀ n : ℕ, 0 < n → (B^n.primeFactors.card)^32 ≤ C^32*n)
    {j q : ℕ} (p : 0 < q) (h : q ≤ shellTop j) :
    B^q.primeFactors.card ≤ C*2^j := by
  apply le_of_pow_le_pow_left₀ (n := 32) (by decide) (by positivity)
  rw [mul_pow]
  apply (u q p).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [shell_power] at h
  exact_mod_cast h
end
end LargeGaps
