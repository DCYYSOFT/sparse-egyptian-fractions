import LargeGaps.CharBlocks
namespace LargeGaps
open Finset DirichletCharacter
open scoped ComplexConjugate
noncomputable section

structure PrimitiveChar where
  q : ℕ
  pos : 0 < q
  χ : DirichletCharacter ℂ q
  prim : χ.IsPrimitive

theorem lift_char {d q : ℕ} (χ : DirichletCharacter ℂ d) (dvd : d ∣ q)
    (n : ℕ) (h : n.Coprime q) : changeLevel dvd χ (n:ZMod q) = χ (n:ZMod d) := by
  have u := (ZMod.isUnit_iff_coprime _ _).mpr h
  exact (changeLevel_eq_cast_of_dvd χ dvd u.unit).trans
    (congrArg χ (ZMod.cast_natCast dvd n))

namespace PrimitiveChar
variable (x y : PrimitiveChar)

def val (n : ℕ) := x.χ (n:ZMod x.q)
theorem bound (n : ℕ) : ‖x.val n‖ ≤ 1 := x.χ.norm_le_one _
theorem mult (a b : ℕ) : x.val (a*b) = x.val a*x.val b := by
  rw [val,Nat.cast_mul,map_mul]; rfl

theorem lift_unique {m : ℕ} [NeZero m] (hx : x.q ∣ m) (hy : y.q ∣ m)
    (eq : changeLevel hx x.χ = changeLevel hy y.χ) : x = y := by
  have e := congrArg (fun ψ : DirichletCharacter ℂ m => ψ.conductor) eq
  simp only [conductor_changeLevel,(show x.χ.conductor = x.q from x.prim),(show y.χ.conductor = y.q from y.prim)] at e
  cases x with
  | mk q p χ h =>
    cases y with
    | mk d u ψ l =>
      change q = d at e
      subst d
      have a : χ = ψ := changeLevel_injective hx eq
      subst ψ
      rfl

def cross : DirichletCharacter ℂ (x.q*y.q) :=
  changeLevel (dvd_mul_right _ _) x.χ * (changeLevel (dvd_mul_left _ _) y.χ)⁻¹

theorem cross_ne (h : x ≠ y) : x.cross y ≠ 1 := by
  have : NeZero (x.q*y.q) := ⟨(Nat.mul_pos x.pos y.pos).ne'⟩
  intro e
  exact h (x.lift_unique y (dvd_mul_right _ _) (dvd_mul_left _ _) (mul_inv_eq_one.mp e))

theorem cross_val (n : ℕ) :
    x.cross y (n:ZMod (x.q*y.q)) = x.val n * conj (y.val n) := by
  by_cases t : n.Coprime (x.q*y.q)
  · rw [cross,MulChar.mul_apply,← MulChar.star_apply',lift_char _ _ n t,lift_char _ _ n t]
    rfl
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp t)]
  rw [Nat.coprime_mul_iff_right] at t
  unfold val
  rcases not_and_or.mp t with p|p
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp p),zero_mul]
  rw [MulChar.map_nonunit y.χ (mt (ZMod.isUnit_iff_coprime _ _).mp p),map_zero,mul_zero]
end PrimitiveChar
end
end LargeGaps
