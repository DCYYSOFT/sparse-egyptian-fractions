import Explicit.Weight
namespace Explicit
open Finset
def permitted (E n : ℕ) := n.primeFactors.filter fun q => ¬q ∣ E
def strip (E n : ℕ) := ∏ q ∈ permitted E n, q
variable {E n d q : ℕ}

theorem strip_positive (E n : ℕ) : 0 < strip E n :=
  prod_pos fun q h => (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos

theorem strip_factors (E n : ℕ) : (strip E n).primeFactors = permitted E n :=
  Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1

theorem strip_dvd (E n : ℕ) : strip E n ∣ n :=
  (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)

theorem strip_coprime (E n : ℕ) : (strip E n).Coprime E :=
  Nat.coprime_prod_left_iff.mpr fun q h =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).coprime_iff_not_dvd.mpr (mem_filter.mp h).2

theorem strip_iff (h : n ≠ 0) (s : Squarefree d) :
    d ∣ strip E n ↔ d ∣ n ∧ d.Coprime E := by
  constructor
  · exact fun m => ⟨m.trans (strip_dvd _ _),Nat.Coprime.of_dvd_left m (strip_coprime _ _)⟩
  rintro ⟨m,c⟩
  rw [← Nat.prod_primeFactors_of_squarefree s]
  apply prod_dvd_prod_of_subset
  intro q t
  have a := (Nat.mem_primeFactors.mp t)
  exact mem_filter.mpr ⟨Nat.primeFactors_mono m h t,
    a.1.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left a.2.1 c)⟩

theorem strip_prime (h : n ≠ 0) (p : q.Prime) (a : ¬ q ∣ E) :
    q ∣ strip E n ↔ q ∣ n := ⟨fun g => g.trans (strip_dvd _ _),
      fun g => (strip_iff h p.squarefree).mpr ⟨g,p.coprime_iff_not_dvd.mpr a⟩⟩
end Explicit
