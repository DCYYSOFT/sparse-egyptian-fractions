import Explicit.Screen
namespace Explicit.Geometry.Placement
open Finset
variable {k H K r : ℕ} (S : Placement k K)
theorem safe_class (av : S.Avoids (2*H)) (m : 26*k = H) (h : S.compatible r) :
    ∃ c < S.modulus H, ∀ n, n ≡ c [MOD S.modulus H] → ∀ p : ℕ, p.Prime →
      p ∣ S.modulus H → ∀ a, ¬p ∣ S.slope a*n+S.value r a := by
  let T := (raw H S.points).primeFactors
  have pr (p : ℕ) (u : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors u
  have v (p : ℕ) : ∃ c, p ∈ T → ∀ a, ¬p ∣ S.slope a*c+S.value r a := by
    by_cases z : p ∈ T
    · obtain ⟨c,_,g⟩ := S.admissible av h (by omega) p (pr p z)
      exact ⟨c,fun _ => g⟩
    exact ⟨0,fun u => (z u).elim⟩
  choose f hf using v
  have nz : ∀ i ∈ T, id i ≠ 0 := fun i z => (pr i z).ne_zero
  have pp : Set.Pairwise T (Function.onFun Nat.Coprime id) :=
    fun i a j b e => (Nat.coprime_primes (pr i a) (pr j b)).mpr e
  let c := Nat.chineseRemainderOfFinset f id T nz pp
  refine ⟨c.val,Nat.chineseRemainderOfFinset_lt_prod f id nz pp,?_⟩
  intro n u p hp d a w
  have t : p ∈ T := hp.mem_primeFactors (d.trans (Q_dvd _ _)) (raw_pos _ _).ne'
  have g := (u.of_dvd d).trans (c.property p t)
  exact hf p t a ((((g.mul_left (S.slope a)).add_right (S.value r a)).dvd_iff dvd_rfl).mp w)
end Explicit.Geometry.Placement
