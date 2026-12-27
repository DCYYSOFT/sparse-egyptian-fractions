import Explicit.RayInverse
namespace Explicit.Lattice.Rays
noncomputable section
variable {v : Point}

theorem lift_inv (a : Op) (b : EndV) (h : act a*b = 1) (k : b*act a = 1) :
    ∃ z : Op, a*z = 1 := by
  let u : EndVˣ := ⟨act a,b,h,k⟩
  have t : b ∈ Central := by
    refine Subring.mem_centralizer_iff.mpr fun f l => ?_
    exact Commute.units_inv_right (u := u) (Subring.mem_centralizer_iff.mp a.val.property f l)
  have r : (⟨b,t⟩ : ↥Central) ∈ Subring.center (↥Central) := by
    refine Subring.mem_center_iff.mpr fun g => Subtype.ext ?_
    have e : g.val*act a = act a*g.val := congrArg Subtype.val (Subring.mem_center_iff.mp a.property g)
    exact Commute.units_inv_right (u := u) e
  refine ⟨⟨⟨b,t⟩,r⟩,act_inj ?_⟩
  rw [map_one]
  exact h

theorem diff_unit (p : 0 < grade v) : ∃ z : Op, (1-ray v)*z = 1 := by
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective (diff v) ⟨diff_inj p,diff_surj p⟩
  apply lift_inv _ e.symm.toLinearMap
  · exact LinearMap.ext fun f => e.apply_symm_apply f
  · exact LinearMap.ext fun f => e.symm_apply_apply f

def along (v : Point) : Op :=
  if p : 0 < grade v then (diff_unit p).choose else 0

theorem along_eq (p : 0 < grade v) : (1-ray v)*along v = 1 := by
  rw [along,dite_eq_left p]
  exact (diff_unit p).choose_spec

theorem along_step (p : 0 < grade v) (f : V) (x : Point) :
    (act (along v) f).val x = f.val x+(act (along v) f).val (x-v) := by
  have h := congrArg (fun z : Op => (act z f).val x) (along_eq p)
  exact sub_eq_iff_eq_add.mp h
end
end Explicit.Lattice.Rays
