import LargeGaps.PrimitiveList
namespace LargeGaps
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
variable {q X a n : ℕ} [NeZero q]

theorem inverse_unit_char (χ : DirichletCharacter ℂ q) {u : ZMod q} (hu : IsUnit u) :
    χ u⁻¹ = conj (χ u) := by
  obtain ⟨v,rfl⟩ := hu
  change _ = star (χ _)
  rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]

theorem orthogonal_ap (h : q^200 ≤ X) (ha : a.Coprime q) (hn : n.Coprime q) :
    (if n ≡ a [MOD q] then (q.totient:ℂ) else 0) =
      1 + ∑ x ∈ charList X, if x.q ∣ q then conj (x.val a) * x.val n else 0 := by
  have u := (ZMod.isUnit_iff_coprime _ _).mpr ha
  have v := (ZMod.isUnit_iff_coprime _ _).mpr hn
  have t := sum_char_inv_mul_char_eq ℂ u (n:ZMod q)
  simp only [show (a:ZMod q) = n ↔ n ≡ a [MOD q] from eq_comm.trans (ZMod.natCast_eq_natCast_iff _ _ _)] at t
  rw [← t,← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q)),
    inverse_unit_char _ u,MulChar.one_apply u,MulChar.one_apply v,map_one,one_mul,
    ← primitive_list h (fun x => conj (x.val a) * x.val n)]
  congr 1
  apply sum_congr rfl
  intro χ _
  have e (b : ℕ) (hb : b.Coprime q) : (sourceChar χ).val b = χ (b:ZMod q) := by
    rw [PrimitiveChar.val,← lift_char _ (source_dvd χ) b hb,source_lift]
  rw [inverse_unit_char _ u,e a ha,e n hn]
end
end LargeGaps
