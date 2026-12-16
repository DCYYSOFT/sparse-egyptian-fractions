import Erdos287.Row
import Erdos287.PrimeCheck

/- A separate one-row certificate for the entire requested extension.
   There is no change to the original R9 table or its row membership. -/
namespace Erdos287.R72
open Finset Erdos287.R9

set_option maxRecDepth 32000
set_option maxHeartbeats 0

def extra : Row := (117348821, 127)
def T : ℕ := threshold finalRow
def W : ℕ := threshold extra

/-- A Lucas tree for the small base. Each outgoing pair records the
multiplicity and the certificate of the corresponding prime factor. -/
def baseCert : Cert :=
  .node 117348821 2 [
    (2, .two), (1, .node 5 2 [(2, .two)]),
    (1, .node 179 2 [
      (1, .two), (1, .node 89 3 [
        (3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]),
    (1, .node 32779 3 [
      (1, .two), (3, .node 3 2 [(1, .two)]),
      (1, .node 607 3 [
        (1, .two), (1, .node 3 2 [(1, .two)]),
        (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])])])]

theorem extra_base_prime : Nat.Prime extra.1 :=
  checkTree_prime 16 baseCert (by decide +kernel)

theorem extra_top_prime : Nat.Prime (W+1) :=
  top_prime_of_check extra extra_base_prime (by decide +kernel)

/-- All comparisons with the new row are small kernel computations. -/
theorem placement : 0 < T ∧ 3*T ≤ 2*W ∧ W ≤ 2*T ∧ 137 < W := by
  decide +kernel

/-- A row need not occur in the original table. Positivity, a unit sum,
and the crossing condition suffice throughout this entire interval. -/
theorem row_interval {q r M : ℕ} (hp : q.Prime) (hr : 0 < r) (base : 137 < q)
    (hP : (2*q^r+1).Prime) (big : 137 < 2*q^r) (low : 2*q^r < M)
    (mlim : (M : ℝ) ≤ ((2*q^r : ℕ) : ℝ) * Real.exp 1) (A : Finset ℕ)
    (bounds : ∀ i ∈ A, 0 < i ∧ i ≤ M)
    (unit : ∑ i ∈ A, (1 : ℝ)/i = 1)
    (cross : ∀ t, t < M → (∃ i ∈ A, i ≤ t) → t ∈ A ∨ t+1 ∈ A) : False := by
  have ht : 0 < 2*q^r := by omega
  have high : M < 3 * (2*q^r) := by
    have h := mul_lt_mul_of_pos_left Real.exp_one_lt_three
      (by exact_mod_cast ht : (0 : ℝ) < ((2*q^r : ℕ) : ℝ))
    rw [mul_comm _ (3 : ℝ)] at h
    exact_mod_cast mlim.trans_lt h
  have touches := touches_left A ht low mlim (fun i hi => (bounds i hi).2) unit
  have miss := omit_multiple hp hr (Or.inl base) A (fun i hi => (bounds i hi).1)
    (fun i hi => by have := (bounds i hi).2; omega) unit
  have miss' := omit_multiple (r := 1) hP (by decide) (Or.inl (by omega)) A
    (fun i hi => (bounds i hi).1)
    (fun i hi => by have := (bounds i hi).2; simp only [pow_one]; omega) unit
  rcases cross _ low touches with h | h
  · exact miss.2 (by simpa only [Nat.mul_comm] using h)
  · exact miss'.1 (by simpa only [pow_one, Nat.mul_one] using h)

theorem extra_excludes {M : ℕ} (lo : W < M) (hi : (M : ℝ) ≤ (W : ℝ)*Real.exp 1) (A : Finset ℕ)
    (bounds : ∀ i ∈ A, 0 < i ∧ i ≤ M)
    (unit : ∑ i ∈ A, (1 : ℝ)/i = 1)
    (cross : ∀ t, t < M → (∃ i ∈ A, i ≤ t) → t ∈ A ∨ t+1 ∈ A) : False :=
  row_interval (r := extra.2) extra_base_prime (by decide) (by decide)
    extra_top_prime placement.2.2.2 lo hi A bounds unit cross

#print axioms extra_base_prime
#print axioms extra_top_prime
#print axioms placement
#print axioms extra_excludes
end Erdos287.R72
