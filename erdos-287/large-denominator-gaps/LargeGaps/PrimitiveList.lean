import LargeGaps.CharHead
namespace LargeGaps
open Finset DirichletCharacter
open scoped Classical
noncomputable section
variable {q X : ℕ} [NeZero q]

def charList (X : ℕ) : Finset PrimitiveChar :=
  letI := finite_char_head X
  ((Set.toFinite {x : PrimitiveChar | x.q ≤ X ∧ x.χ ≠ 1}).toFinset).filter (fun x => x.q^200 ≤ X)

theorem charList_mem (x : PrimitiveChar) :
    x ∈ charList X ↔ x.q^200 ≤ X ∧ x.χ ≠ 1 := by
  simp only [charList,mem_filter,Set.Finite.mem_toFinset,Set.mem_setOf_eq]
  exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨(Nat.le_self_pow (by decide) _).trans a.1,a.2⟩,a.1⟩⟩

def sourceChar (χ : DirichletCharacter ℂ q) : PrimitiveChar :=
  ⟨χ.conductor,Nat.pos_of_ne_zero χ.conductor_ne_zero,χ.primitiveCharacter,
    χ.primitiveCharacter_isPrimitive⟩

theorem source_dvd (χ : DirichletCharacter ℂ q) : (sourceChar χ).q ∣ q := χ.conductor_dvd_level

theorem source_lift (χ : DirichletCharacter ℂ q) :
    changeLevel (source_dvd χ) (sourceChar χ).χ = χ := χ.changeLevel_primitiveCharacter

theorem primitive_list (h : q^200 ≤ X) (F : PrimitiveChar → ℂ) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, F (sourceChar χ) =
    ∑ x ∈ charList X, if x.q ∣ q then F x else 0 := by
  rw [← sum_filter]
  apply sum_bij (fun χ _ => sourceChar χ)
  · intro χ m
    refine mem_filter.mpr ⟨(charList_mem _).mpr ⟨(Nat.pow_le_pow_left
      (Nat.le_of_dvd (NeZero.pos q) (source_dvd χ)) _).trans h,?_⟩,source_dvd χ⟩
    intro e
    have a := source_lift χ
    rw [e,changeLevel_one] at a
    exact (mem_erase.mp m).1 a.symm
  · intro χ _ ψ _ e
    have a := source_lift χ
    have b := source_lift ψ
    revert a
    generalize source_dvd χ = d
    revert d
    rw [e]
    exact fun _ t => t.symm.trans b
  · intro x m
    obtain ⟨u,d⟩ := mem_filter.mp m
    let χ := changeLevel d x.χ
    refine ⟨χ,mem_erase.mpr ⟨?_,mem_univ _⟩,PrimitiveChar.lift_unique _ _ (source_dvd χ) d (source_lift χ)⟩
    intro e
    exact ((charList_mem _).mp u).2 (changeLevel_injective d (e.trans (changeLevel_one d).symm))
  · intros; rfl
end
end LargeGaps
