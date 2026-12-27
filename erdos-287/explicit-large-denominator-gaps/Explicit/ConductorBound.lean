import Explicit.PrimitiveShape
namespace Explicit.Distribution
open DirichletCharacter Finset
variable {q X : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem primitive_smooth (u : χ.IsPrimitive) (v : χ^2 = 1) (h : 8 ≤ X)
    (t : ∀ p ∈ q.primeFactors, p ≤ X) : q ≤ X^X := by
  have c : q.primeFactors ⊆ Icc 1 X := fun p m =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_primeFactors m,t p m⟩
  have w := card_le_card c
  rw [Nat.card_Icc] at w
  refine (Nat.prod_primeFactors_pow_factorization (NeZero.ne q)).le.trans ?_
  refine le_trans (b := ∏ _p ∈ q.primeFactors, X) (prod_le_prod ?_) ?_
  · intro p m
    have a := Nat.prime_of_mem_primeFactors m
    by_cases b : p = 2
    · subst p
      have e : q.factorization 2 ≤ 3 := by
        by_contra! l
        exact primitive_two u v ((a.pow_dvd_iff_le_factorization (k := 4) (NeZero.ne q)).mpr l)
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans h
    · have e : q.factorization p ≤ 1 := by
        by_contra! l
        exact primitive_odd u v a b ((a.pow_dvd_iff_le_factorization (NeZero.ne q)).mpr l)
      exact (Nat.pow_le_pow_right a.pos e).trans ((pow_one p).le.trans (t p m))
  · rw [prod_const]
    exact Nat.pow_le_pow_right (by omega) (by omega)
end Explicit.Distribution
