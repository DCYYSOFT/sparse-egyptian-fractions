import Explicit.MeshCost
namespace Explicit.Mark
open Real Finset ArithmeticFunction
noncomputable section
variable {α : Type*} {F N j : ℕ} {s : ℝ}

def alt (j : ℕ) (s : ℝ) (S : Finset α) (x : α → ℝ) :=
  ∑ T ∈ S.powerset, (-1:ℝ)^T.card * ramp j s (∑ i ∈ T, x i)

theorem alt_sieve (a : 0 < F) (j N : ℕ) (s : ℝ) :
    alt j s F.primeFactors (coord N) = sieve j N F s := by
  classical
  let f := fun T : Finset ℕ => ∏ p ∈ T, p
  have h (T) (i : T ∈ F.primeFactors.powerset) : (f T).primeFactors = T :=
    Nat.primeFactors_prod fun p m => Nat.prime_of_mem_primeFactors (mem_powerset.mp i m)
  have b (T) (i : T ∈ F.primeFactors.powerset) : Squarefree (f T) := by
    have e := Nat.squarefree_prod_primeFactors (f T)
    rwa [h T i] at e
  have e : sieve j N F s = ∑ d ∈ F.divisors.filter Squarefree,
      (moebius d:ℝ)*ramp j s (coord N d) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d i u
    have y : ¬ Squarefree d := fun t => u (mem_filter.mpr ⟨i,t⟩)
    simp [moebius_eq_zero_of_not_squarefree y]
  rw [e,alt]
  apply sum_bij (fun T _ => f T)
  · intro T i
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ id
      (mem_powerset.mp i)).trans (Nat.prod_primeFactors_dvd _),a.ne'⟩,b T i⟩
  · intro T i U k g
    rw [← h T i,← h U k,g]
  · intro d i
    obtain ⟨t,u⟩ := mem_filter.mp i
    exact ⟨d.primeFactors,mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.dvd_of_mem_divisors t) a.ne'),Nat.prod_primeFactors_of_squarefree u⟩
  · intro T i
    have p (q : ℕ) (u : q ∈ T) : q.Prime := Nat.prime_of_mem_primeFactors (mem_powerset.mp i u)
    have v : 0 < f T := prod_pos fun q u => (p q u).pos
    rw [moebius_apply_of_squarefree (b T i),
      ← (cardDistinctFactors_eq_cardFactors_iff_squarefree v.ne').mpr (b T i),
      cardDistinctFactors_eq_card_primeFactors,h T i,Int.cast_pow,Int.cast_neg,Int.cast_one]
    unfold coord f
    rw [Nat.cast_prod,Real.log_prod (fun q u => (Nat.cast_pos.mpr (p q u).pos).ne'),sum_div]
end
end Explicit.Mark
