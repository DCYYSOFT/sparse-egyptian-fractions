import Explicit.Weight
namespace Explicit.Design
open Geometry Finset
variable {k H p q : ℕ} (D : Design k H p)

theorem positive (n : ℕ) (a : Label k) : 0 < D.F n a := by
  have g := D.S.value_spec D.comp a
  have t : 0 < localProduct D.S.D a * D.S.value D.r a := by rw [g];omega
  have u := Nat.pos_of_mul_pos_left t
  unfold F
  omega

theorem admissible_root (hp : q.Prime) (u : ¬ q ∣ D.modulus) (a : Label k) :
    ∃ x : ℕ, ∀ n, q ∣ D.F n a ↔ n ≡ x [MOD q] := by
  have c := D.S.prime_to_slope hp u a
  obtain ⟨v,t⟩ := negative_inverse hp.pos c.symm
  let x := v * D.S.value D.r a
  have m : q ∣ D.F x a := by
    rw [F,show D.S.slope a*x + D.S.value D.r a =
      (D.S.slope a*v+1)*D.S.value D.r a by unfold x; ring]
    exact dvd_mul_of_dvd_left t _
  refine ⟨x,fun n => ⟨fun z => ?_,fun z => ?_⟩⟩
  · exact Placement.prime_injective hp (D.S.primitive D.av D.comp _) z m
  · exact ((((z.mul_left _).add_right _).dvd_iff dvd_rfl).mpr m)

theorem excluded_slope (hp : q.Prime) (u : ¬ q ∣ D.forbidden) (a : Label k) :
    q.Coprime (D.S.slope a) :=
  D.S.prime_to_slope hp (fun m => u (dvd_mul_of_dvd_right m p)) _

theorem forbidden_large (hp : q.Prime) (m : ¬ q ∣ D.forbidden) : H^2 < q :=
  lt_of_not_ge (fun u => m (D.small_primes _ hp u))

theorem reduced_hit (hp : q.Prime) (h : q ∣ D.modulus) {n : ℕ}
    (t : n ≡ D.c [MOD D.modulus]) (a : Label k) : ¬q ∣ D.F n a :=
  D.safe n t q hp h a
end Explicit.Design
