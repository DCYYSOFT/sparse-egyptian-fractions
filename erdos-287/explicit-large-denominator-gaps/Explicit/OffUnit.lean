import Explicit.OffClass
namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
variable {k H p B d : ℕ} (D : Design k H p)
variable (e : Order k H d) (f : D.poolAt B → Pick (Fin (H-d)))

theorem slope_support {q : ℕ} (hq : q.Prime) (a : Label k) (v : q ∣ D.S.slope a) :
    q ∣ D.modulus := by
  by_contra g
  exact hq.coprime_iff_not_dvd.mp (D.S.prime_to_slope hq g a) v

theorem slope_ext {z : ℕ} (h : z.Coprime D.modulus) (a : Label k) :
    z.Coprime (D.S.slope a * D.modulus) := by
  refine Nat.Coprime.mul_right (Nat.coprime_of_dvd ?_) h
  intro q hq u v
  exact hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left u h) (D.slope_support hq a v)

theorem joint_omit : p.Coprime (D.joint f) := by
  unfold joint jointMod
  exact Nat.coprime_prod_right_iff.mpr fun q _ => Nat.Coprime.symm
    ((underlying_prime _ q).coprime_iff_not_dvd.mpr
      fun m => D.allowed q (dvd_mul_of_dvd_left m D.modulus))

theorem off_unit {x : ℕ} (u : x ≡ D.c [MOD D.modulus])
    (h : hits (LargeGaps.off e (D.reduced x)) (D.poolAt B) f) (j : Fin d) :
    (D.F x (e (.inr j))).Coprime (D.S.slope (e (.inr j)) * D.modulus * D.joint f) := by
  refine Nat.Coprime.mul_right (D.slope_ext ?_ _) ?_
  · exact Nat.coprime_of_dvd fun q hq a b => D.reduced_hit hq b u _ a
  · unfold joint jointMod
    refine Nat.coprime_prod_right_iff.mpr fun q m => Nat.Coprime.symm
      ((underlying_prime _ q).coprime_iff_not_dvd.mpr ?_)
    intro v
    obtain ⟨⟨i,b⟩,g⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp m).2
    have w := (h q i b g).trans (strip_dvd _ _)
    have r := D.S.unique_root (underlying_prime _ q)
      (fun t => D.allowed q (dvd_mul_of_dvd_right t p)) D.comp
      (a := e (.inr j)) (b := e (.inl i)) (n := x) v w
    cases e.injective r
end
end Explicit.Design
