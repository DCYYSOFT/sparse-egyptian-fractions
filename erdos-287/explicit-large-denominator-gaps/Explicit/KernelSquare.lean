import Explicit.ConductorCost
import Mathlib.NumberTheory.DirichletCharacter.Basic
namespace Explicit.Distribution
open DirichletCharacter
variable {q d : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem ker_difference (hd : d ∣ q) (x : (ZMod q)ˣ) (h : x ∈ (ZMod.unitsMap hd).ker) :
    ∃ t : ZMod q, (x : ZMod q)-1 = d*t := by
  have a := ZMod.unitsMap_val hd x
  rw [MonoidHom.mem_ker] at h
  rw [h,Units.val_one] at a
  let y := (x : ZMod q) - 1
  have z : (y.val : ZMod d) = 0 := by
    rw [← ZMod.cast_natCast hd,ZMod.natCast_zmod_val]
    change ZMod.castHom hd (ZMod d) ((x:ZMod q)-1) = 0
    rw [map_sub,map_one]
    exact sub_eq_zero.mpr a.symm
  obtain ⟨t,m⟩ := (ZMod.natCast_eq_zero_iff _ _).mp z
  refine ⟨t,?_⟩
  change y = _
  conv => lhs; rw [← ZMod.natCast_zmod_val y,m,Nat.cast_mul]

theorem no_kernel_square (u : χ.IsPrimitive) (v : χ^2 = 1) (hd : d ∣ q) (t : d < q)
    (z : ZMod q) (a : 2*z = d) (b : z^2 = 0) : False := by
  have f : FactorsThrough χ d := by
    rw [factorsThrough_iff_ker_unitsMap hd]
    intro x h
    obtain ⟨r,w⟩ := ker_difference hd x h
    have e : (x:ZMod q) = (1+z*r)^2 := by
      rw [sub_eq_iff_eq_add.mp w,← a,add_sq,mul_pow,b]
      ring
    have i : IsUnit (1+z*r) := IsUnit.of_mul_eq_one (1-z*r) (by
      rw [← sq_sub_sq,mul_pow,b];ring)
    rw [MonoidHom.mem_ker,Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one,e,map_pow,
      ← MulChar.pow_apply' χ (by decide : 2 ≠ 0),v,MulChar.one_apply i]
  have m : χ.conductor ≤ d := Nat.sInf_le ((mem_conductorSet_iff χ).mpr f)
  exact t.not_ge (u ▸ m)
end Explicit.Distribution
