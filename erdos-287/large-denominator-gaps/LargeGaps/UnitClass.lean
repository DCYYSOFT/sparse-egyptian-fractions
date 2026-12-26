import LargeGaps.Affine
namespace LargeGaps

theorem unit_class {A R d : ℕ} {B n₀ n : ℤ}
    (unit : IsUnit ((A:ZMod (A*R))*n₀+B))
    (h : (R:ℤ) ∣ n-n₀) (e : (d:ℤ) ∣ A*n+B) : d.Coprime (A*R) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨z,hz⟩ := e
  have eq : ((A*n₀+B : ℤ) : ZMod (A*R)) = ((d*z:ℤ) : ZMod (A*R)) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
    refine ⟨k,?_⟩
    push_cast
    linear_combination (A:ℤ)*hk - hz
  push_cast at eq
  rw [eq] at unit
  obtain ⟨u,hu⟩ := unit
  apply (ZMod.isUnit_iff_coprime ..).mp
  apply IsUnit.of_mul_eq_one ((z:ZMod (A*R))*(u⁻¹ : (ZMod (A*R))ˣ))
  rw [← mul_assoc,← hu,Units.mul_inv]
end LargeGaps
