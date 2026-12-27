import Explicit.Potential
namespace Explicit.Sieve
open Real Finset
def largeFactors (H n : ℕ) := n.primeFactors.filter (fun p => H^4 < p)

theorem large_count {H n : ℕ} (h : 2 ≤ H) (hn : 0 < n)
    (b : n ≤ 2 * H^(54*H)) : (largeFactors H n).card ≤ 14*H := by
  have a : (H^4)^(largeFactors H n).card ≤ n := by
    have m := Nat.le_of_dvd hn ((prod_dvd_prod_of_subset _ _ id
      (show largeFactors H n ⊆ n.primeFactors from filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd _))
    refine le_trans ?_ m
    rw [← prod_const]
    exact prod_le_prod fun p hp => (mem_filter.mp hp).2.le
  have t : H^(4*(largeFactors H n).card) ≤ H^(54*H+1) := by
    rw [pow_mul,pow_succ' H (54*H)]
    exact a.trans (b.trans (Nat.mul_le_mul_right _ h))
  have s := (Nat.pow_le_pow_iff_right (show 1 < H by omega)).mp t
  omega

def differences (T : Finset ℕ) (H : ℕ) :=
  (T ×ˢ T).biUnion fun a => largeFactors H (a.1 - a.2)

theorem differences_bound {T : Finset ℕ} {H : ℕ} (h : 2 ≤ H) (c : T.card ≤ H)
    (b : ∀ n ∈ T, n ≤ 2*H^(54*H)) : (differences T H).card ≤ 14*H^3 := by
  have t (a : ℕ × ℕ) (m : a ∈ T ×ˢ T) : (largeFactors H (a.1-a.2)).card ≤ 14*H := by
    by_cases p : a.1-a.2 = 0
    · simp [p,largeFactors]
    exact large_count h (Nat.pos_of_ne_zero p) ((Nat.sub_le _ _).trans (b _ (mem_product.mp m).1))
  refine card_biUnion_le.trans ((sum_le_sum t).trans ?_)
  rw [sum_const,smul_eq_mul,card_product]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul c c)).trans_eq (by ring)
end Explicit.Sieve
