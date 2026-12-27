import Explicit.Strip
import Explicit.Roots
import LargeGaps.TupleSquare

namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
variable {k H p : ℕ} (D : Design k H p)

def reduced (n : ℕ) (a : Label k) := strip D.forbidden (D.F n a)
def poolAt (B : ℕ) := (LargeGaps.cutoff (H^2) B).filter fun q => ¬ q.val ∣ D.forbidden

theorem allowed {B : ℕ} (q : D.poolAt B) :
    ¬ underlying (D.poolAt B) q ∣ D.forbidden := (mem_filter.mp q.property).2

theorem isolation {n B : ℕ} (h : ∀ a, D.F n a ≤ B) :
    isolated (D.reduced n) (D.poolAt B) := by
  refine ⟨fun _ => strip_positive _ _,?_,?_⟩
  · intro a q m
    rw [reduced,strip_factors] at m
    obtain ⟨t,u⟩ := mem_filter.mp m
    have z := Nat.prime_of_mem_primeFactors t
    let r : Above (H^2) := ⟨q,z,D.forbidden_large z u⟩
    have e : r.val ≤ B := (Nat.le_of_dvd (D.positive n a) (Nat.dvd_of_mem_primeFactors t)).trans (h a)
    exact ⟨⟨r,mem_filter.mpr ⟨cutoff_covers _ _ r e,u⟩⟩,rfl⟩
  · intro q i j u v
    exact D.S.unique_root (underlying_prime _ q)
      (fun m => D.allowed q (dvd_mul_of_dvd_right m p)) D.comp
      (u.trans (strip_dvd _ _)) (v.trans (strip_dvd _ _))

theorem sieve_eq (l : 1940400 ≤ Real.log H) (N n : ℕ) :
    D.sieveSum l N n = LargeGaps.sieveSum (D.reduced n) (D.tailIntegral l) (Real.log N)⁻¹ := by
  classical
  unfold Design.sieveSum LargeGaps.sieveSum realCoeff
  simp only [coord,div_eq_inv_mul]
  symm
  have h : ∀ a, 0 < D.reduced n a := fun _ => strip_positive _ _
  apply sum_subset
  · intro d m
    apply Fintype.mem_piFinset.mpr
    intro a
    have v := ((mem_squareTuples h).mp m a).1
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨v.trans (strip_dvd _ _),(D.positive n a).ne'⟩,
      Nat.Coprime.of_dvd_left v (strip_coprime _ _)⟩
  · intro d m g
    have b : ¬ ∀ i, Squarefree (d i) := by
      intro y
      apply g
      apply (mem_squareTuples h).mpr
      intro i
      have t := mem_filter.mp (Fintype.mem_piFinset.mp m i)
      exact ⟨(strip_iff (D.positive n i).ne' (y i)).mpr ⟨(Nat.mem_divisors.mp t.1).1,t.2⟩,y i⟩
    obtain ⟨i,w⟩ := not_forall.mp b
    rw [prod_eq_zero (mem_univ i) ?_,zero_mul]
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree w, Int.cast_zero]
end
end Explicit.Design
