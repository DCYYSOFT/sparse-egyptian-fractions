import Explicit.EraseCount
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
open scoped Classical
variable {k H p N B : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R : Fin 2 → RampData) (i : Fin 2) (q : Above (H^2))
def forcedSum (N r : ℕ) :=
  ∑ n ∈ D.grid N, if r ∣ D.F n (e (.inr i)) then
    D.pairedAt e (D.sheet l e R) (D.sheet l e R) N n else 0

theorem forced_expand (a : ¬q.val ∣ D.modulus) (h : D.ceiling N ≤ B)
    (A : (Fin (H-2) ⊕ Fin 2 → ℝ) → ℝ)
    (g : ∀ n, q.val ∣ D.F n (e (.inr i)) →
      LargeGaps.sieveSum (D.forcedPull e i q.val n) A (log N)⁻¹ =
      LargeGaps.sieveSum (D.pulled e n) (D.sheet l e R) (log N)⁻¹) :
    D.forcedSum l e R i N q.val =
      ∑ f : (D.poolAt B).erase q → Pick (Fin (H-2) ⊕ Fin 2),
        twin ((D.poolAt B).erase q) A A N f *
          ∑ n ∈ D.grid N, if q.val ∣ D.F n (e (.inr i)) then
            (if hits (D.pulled e n) ((D.poolAt B).erase q) f then (1:ℝ) else 0) else 0 := by
  simp only [mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro n u
  by_cases d : q.val ∣ D.F n (e (.inr i))
  · have v : ∀ j, D.F n j ≤ B := fun j =>
      (le_sup (f := D.F n) (mem_univ j)).trans ((le_sup
        (f := fun n => univ.sup (D.F n)) (mem_filter.mp u).1).trans h)
    rw [ite_eq_left d,pairedAt,← g n d,twin_sieve (D.forced_isolated e i q v d a)]
    simp only [d,ite_true,D.forced_hits,mul_ite,mul_one,mul_zero]
  simp [d]
end
end Explicit.Design
