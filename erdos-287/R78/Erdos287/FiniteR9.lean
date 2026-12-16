import Erdos287.FinBridge
import Erdos287.Row
import Erdos287.Primes

namespace Erdos287.R9
open Finset

theorem finite_R9 (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hu : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (hM : s ⟨k-1, by omega⟩ ≤ ⌊2 * Real.exp 1 * (116946569 : ℝ)^127⌋₊) :
    3 ≤ max_gap k s := by
  classical
  by_contra hg
  let M := s ⟨k-1, by omega⟩
  let A := univ.image s
  obtain ⟨small, bounds, unit, cross⟩ := counterexample hk s hs h0 hu hg
  obtain ⟨r, hr, hlo, hhi⟩ := full_cover small (endpoint_eq ▸ hM)
  exact row_excludes r hr (base_prime r hr) (top_prime r hr) M A small hlo hhi bounds unit cross

#print axioms finite_R9
end Erdos287.R9
