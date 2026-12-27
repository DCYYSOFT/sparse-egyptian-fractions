import Explicit.EraseClass
namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
variable {k H p B : ℕ} (D : Design k H p)
variable {ι : Type*} (e : ι → Label k)
variable (r : Above (H^2)) (f : (D.poolAt B).erase r → Pick ι)
open scoped Classical in
theorem erase_count (a : Label k) (hr : ¬r.val ∣ D.modulus) (N : ℕ) :
    |(∑ n ∈ D.grid N, if r.val ∣ D.F n a then
      (if hits (D.pulled e n) ((D.poolAt B).erase r) f then (1:ℝ) else 0) else 0) -
      D.width*N/(D.modulus * r.val * jointMod (underlying ((D.poolAt B).erase r)) f : ℕ)| ≤ 2 := by
  obtain ⟨v,h⟩ := D.erase_simultaneous e r f
  obtain ⟨x,t⟩ := D.admissible_root r.property.1 hr a
  have c : (D.modulus*r.val).Coprime (jointMod (underlying ((D.poolAt B).erase r)) f) :=
    Nat.coprime_prod_right_iff.mpr fun q _ => Nat.Coprime.symm
      ((underlying_prime _ q).coprime_iff_not_dvd.mpr fun m =>
        ((underlying_prime _ q).dvd_mul.mp m).elim
          (fun g => D.erase_allowed r q (dvd_mul_of_dvd_right g p)) (D.erase_neq r q))
  have b := (r.property.1.coprime_iff_not_dvd.mpr hr).symm
  have u : 0 < D.modulus := Nat.zero_lt_of_lt D.range_c
  rw [grid,sum_filter]
  convert D.window_count N _ (Nat.chineseRemainder c (Nat.chineseRemainder b D.c x) v)
    (Nat.mul_pos (Nat.mul_pos u r.property.1.pos) (joint_pos (underlying_prime _) f)) using 3
  apply sum_congr rfl
  intro n _
  rw [← Sieve.hit_crt c,← Sieve.hit_crt b]
  simp only [Sieve.hit,t,h,ite_mul,one_mul,zero_mul]
end
end Explicit.Design
