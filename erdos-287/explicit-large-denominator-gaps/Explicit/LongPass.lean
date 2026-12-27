import Explicit.OscSize
namespace Explicit.Design
open Geometry LargeGaps Finset
noncomputable section
variable {k H p q B n : ℕ} (D : Design k H p) (e : Order k H 2) (i : Fin 2)
abbrev PathIndex (B q : ℕ) := D.controlPool B q → Pick (Fin (H-2))
variable (f : D.PathIndex B q)
def pathJoint := jointMod (underlying (D.controlPool B q)) f
def pathBase := D.modulus*(D.pathJoint f*q)
def longPass (n : ℕ) := n ≡ D.c [MOD D.modulus] ∧
  hits (LargeGaps.off e (D.reduced n)) (D.controlPool B q) f ∧ q ∣ D.F n (e (.inr i))

theorem path_pos (v : q = 1 ∨ q.Prime) : 0 < D.pathBase f :=
  Nat.mul_pos (Nat.zero_lt_of_lt D.range_c) (Nat.mul_pos (joint_pos (underlying_prime _) f)
    (v.elim (fun h => h.symm ▸ Nat.one_pos) Nat.Prime.pos))

theorem long_pass_iff (v : q = 1 ∨ q.Prime) (u : q.Coprime D.modulus)
    (g : D.longPass e i f n) (x : ℕ) : D.longPass e i f x ↔ x ≡ n [MOD D.pathBase f] := by
  obtain ⟨t,h⟩ := D.long_class (fun j => e (.inl j)) f (e (.inr i)) v u
  have r := (h n).mp g
  exact (h x).trans ⟨fun b => b.trans r.symm,fun b => b.trans r⟩

theorem long_unit (g : D.longPass e i f n) (j : Fin 2) :
    (D.F n (e (.inr j))).Coprime (D.S.slope (e (.inr j))*D.modulus*D.pathJoint f) := by
  refine Nat.Coprime.mul_right (D.slope_ext ?_ _) ?_
  · exact Nat.coprime_of_dvd fun r hr x b => D.reduced_hit hr b g.1 _ x
  · unfold pathJoint jointMod
    refine Nat.coprime_prod_right_iff.mpr fun r m => Nat.Coprime.symm
      ((underlying_prime _ r).coprime_iff_not_dvd.mpr ?_)
    intro z
    obtain ⟨⟨a,b⟩,y⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp m).2
    have w := (g.2.1 r a b y).trans (strip_dvd _ _)
    have t := e.injective (D.S.unique_root (underlying_prime _ r)
      (fun t => D.control_allowed r (dvd_mul_of_dvd_right t p)) D.comp w z)
    cases t

theorem other_unit (g : D.longPass e i f n) (j : Fin 2) (ne : j ≠ i) :
    (D.F n (e (.inr j))).Coprime (D.F n (e (.inr i))) := by
  refine Nat.coprime_of_dvd fun r hr a b => ?_
  have t := e.injective (D.S.unique_root hr (fun d => D.reduced_hit hr d g.1 _ a) D.comp a b)
  exact ne (Sum.inr.inj t)
end
end Explicit.Design
