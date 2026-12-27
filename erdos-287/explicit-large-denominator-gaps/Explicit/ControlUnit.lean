import Explicit.ControlClass
namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
variable {k H p B q : ℕ} (D : Design k H p) (e : Order k H 2) (f : D.Assign B q)
theorem control_unit (v : q = 1 ∨ q.Prime) (u : q.Coprime D.forbidden)
    {n : ℕ} (a : n ≡ D.c [MOD D.modulus])
    (h : hits (D.pulled (controlMap e) n) (D.controlPool B q) f)
    (d : q ∣ D.F n (e (.inr 1))) :
    (D.F n (e (.inr 0))).Coprime (D.baseMod (e (.inr 0)) * (D.controlJoint f*q)) := by
  refine Nat.Coprime.mul_right (D.slope_ext ?_ _) (Nat.Coprime.mul_right ?_ ?_)
  · exact Nat.coprime_of_dvd fun r hr x b => D.reduced_hit hr b a _ x
  · unfold controlJoint jointMod
    refine Nat.coprime_prod_right_iff.mpr fun r m => Nat.Coprime.symm
      ((underlying_prime _ r).coprime_iff_not_dvd.mpr ?_)
    intro z
    obtain ⟨⟨i,b⟩,g⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp m).2
    have w := (h r i b g).trans (strip_dvd _ _)
    exact control_missing e i (D.S.unique_root (underlying_prime _ r)
      (fun t => D.control_allowed r (dvd_mul_of_dvd_right t p)) D.comp w z)
  · rcases v with rfl|b
    · simp
    refine Nat.Coprime.symm (b.coprime_iff_not_dvd.mpr fun z => ?_)
    have y := e.injective (D.S.unique_root b
      (fun t => b.coprime_iff_not_dvd.mp u (dvd_mul_of_dvd_right t p)) D.comp z d)
    simp at y
end
end Explicit.Design
