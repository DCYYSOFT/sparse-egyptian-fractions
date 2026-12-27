import Explicit.LevelBessel
import Explicit.Farey
namespace Explicit.SieveBound
open LargeGaps Finset DirichletCharacter
open scoped Classical
noncomputable section
variable {q R : ℕ} [NeZero q]

def atLevel (q : ℕ) (x : PrimitiveChar) : DirichletCharacter ℂ q :=
  if e : x.q = q then e ▸ x.χ else 1

omit [NeZero q] in
theorem atLevel_mk (p : 0 < q) (χ : DirichletCharacter ℂ q) (g : χ.IsPrimitive) :
    atLevel q ⟨q,p,χ,g⟩ = χ := by simp [atLevel]

theorem fiber_sum (I : Finset PrimitiveChar) (S : Finset ℕ) (z : ℕ → ℂ) (h : q ∈ Icc 1 R) :
    ∑ x ∈ I with x.q = q, ‖∑ n ∈ S, z n * x.val n‖^2 ≤
    ∑ i ∈ farey R with i.1 = q, ‖trig S z (ratio i)‖^2 := by
  let J := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)
  have v : ∀ χ ∈ J, χ.IsPrimitive := fun _ t => (mem_filter.mp t).2
  refine le_trans ?_ ((level_sum J v S z).trans ?_)
  · apply sum_le_sum_of_injOn (atLevel q)
    · rintro ⟨r,p,χ,g⟩ i ⟨s,t,ψ,k⟩ j e
      have a : r = q := (mem_filter.mp i).2
      have b : s = q := (mem_filter.mp j).2
      subst r s
      rw [atLevel_mk,atLevel_mk] at e
      subst ψ
      rfl
    · intro y t
      obtain ⟨⟨r,p,χ,g⟩,i,rfl⟩ := mem_image.mp t
      have a : r = q := (mem_filter.mp i).2
      subst r
      rw [atLevel_mk]
      exact mem_filter.mpr ⟨mem_univ _,g⟩
    · rintro ⟨r,p,χ,g⟩ i
      have a : r = q := (mem_filter.mp i).2
      subst r
      rw [atLevel_mk]
      exact le_rfl
    · exact fun _ _ _ => sq_nonneg _
  · apply sum_le_sum_of_injOn (fun a : ZMod q => (q,a.val))
    · exact fun a _ b _ e => ZMod.val_injective q (congrArg Prod.snd e)
    · intro y t
      obtain ⟨a,i,rfl⟩ := mem_image.mp t
      have c : a.val.Coprime q := ZMod.val_coe_unit_coprime (mem_filter.mp i).2.unit
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h,
        mem_range.mpr (a.val_lt.trans_le (mem_Icc.mp h).2)⟩,a.val_lt,c⟩,rfl⟩
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => sq_nonneg _
end
end Explicit.SieveBound
