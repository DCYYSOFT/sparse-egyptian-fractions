import Explicit.HitClass
namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
variable {k H p B : ℕ} (D : Design k H p)
variable {ι : Type*} (e : ι → Label k)
def pulled (n : ℕ) (i : ι) := D.reduced n (e i)
theorem pulled_isolated {n : ℕ} (u : Function.Injective e) (v : ∀ a, D.F n a ≤ B) :
    isolated (D.pulled e n) (D.poolAt B) := by
  obtain ⟨a,b,c⟩ := D.isolation v
  exact ⟨fun i => a (e i),fun i => b (e i),fun q i j f g => u (c q _ _ f g)⟩
variable (f : D.poolAt B → Pick ι)

theorem pulled_simultaneous :
    ∃ v, ∀ n, hits (D.pulled e n) (D.poolAt B) f ↔
      n ≡ v [MOD jointMod (underlying (D.poolAt B)) f] := by
  have loc : ∀ q : D.poolAt B, ∃ x, ∀ n, q ∈ active f →
      (occurs (D.pulled e n) (underlying _ q) (f q) ↔ n ≡ x [MOD underlying _ q]) := by
    intro q
    cases eq : f q with
    | none =>
      exact ⟨0,fun _ m => ((mem_filter.mp m).2 eq).elim⟩
    | some j =>
      obtain ⟨i,u⟩ := j
      have z := underlying_prime _ q
      obtain ⟨x,r⟩ := D.admissible_root z
        (fun m => D.allowed q (dvd_mul_of_dvd_right m p)) (e i)
      refine ⟨x,fun n _ => ?_⟩
      rw [← r n,← strip_prime (D.positive n (e i)).ne' z (D.allowed q)]
      exact ⟨fun h => h i u rfl,by rintro h a b g;cases g;exact h⟩
  choose r t using loc
  obtain ⟨v,w⟩ := crt_class (active f) (underlying _) r (underlying_prime _) (underlying_inj _)
  refine ⟨v,fun n => ?_⟩
  rw [jointMod,← w]
  refine ⟨fun h q m => (t q n m).mp (h q),fun h q => ?_⟩
  by_cases m : f q = none
  · rw [m];intro i j g;cases g
  · have b : q ∈ active f := mem_filter.mpr ⟨mem_univ _,m⟩
    exact (t q n b).mpr (h q b)

open scoped Classical in
theorem pulled_count (N : ℕ) :
    |(∑ n ∈ D.grid N, if hits (D.pulled e n) (D.poolAt B) f then (1:ℝ) else 0) -
      D.width*N/(D.modulus * jointMod (underlying (D.poolAt B)) f : ℕ)| ≤ 2 := by
  obtain ⟨v,h⟩ := D.pulled_simultaneous e f
  have c : D.modulus.Coprime (jointMod (underlying (D.poolAt B)) f) :=
    Nat.coprime_prod_right_iff.mpr fun q _ => Nat.Coprime.symm
      ((underlying_prime _ q).coprime_iff_not_dvd.mpr
        fun m => D.allowed q (dvd_mul_of_dvd_right m p))
  have u : 0 < D.modulus := Nat.zero_lt_of_lt D.range_c
  rw [grid,sum_filter]
  convert D.window_count N _ (Nat.chineseRemainder c D.c v)
    (Nat.mul_pos u (joint_pos (underlying_prime _) f)) using 3
  apply sum_congr rfl
  intro n _
  rw [← Sieve.hit_crt c D.c v n]
  simp only [Sieve.hit,h,ite_mul,one_mul,zero_mul]
end
end Explicit.Design
