import Explicit.SamplePoint
namespace Explicit.SieveBound
open MeasureTheory Set
noncomputable section
variable {ι : Type*} {δ : ℝ} {I : Finset ι} {a : ι → ℝ}

structure Separated (I : Finset ι) (a : ι → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  range : ∀ i ∈ I, 0 ≤ a i ∧ a i + δ ≤ 1
  gap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → a i + δ ≤ a j ∨ a j + δ ≤ a i

theorem Separated.sum (s : Separated I a δ) {f : ℝ → ℝ} (c : Continuous f) (n : ∀ y, 0 ≤ f y) :
    (∑ i ∈ I, ∫ y in a i..a i+δ, f y) ≤ ∫ y in (0:ℝ)..1, f y := by
  let U := fun i => Ioc (a i) (a i+δ)
  have t : (I : Set ι).Pairwise (Function.onFun Disjoint U) := by
    intro i hi j hj v
    apply Set.disjoint_left.mpr
    intro y b d
    obtain ⟨l,r⟩ := b
    obtain ⟨p,q⟩ := d
    rcases s.gap i hi j hj v with g|g <;> linarith
  have m : (⋃ i ∈ I, U i) ⊆ Ioc (0:ℝ) 1 := by
    intro y h
    obtain ⟨i,hi,v⟩ := mem_iUnion₂.mp h
    exact ⟨(s.range i hi).1.trans_lt v.1,v.2.trans (s.range i hi).2⟩
  have w := integral_biUnion_finset (μ := MeasureTheory.volume) (f := f) I (s := U)
    (fun _ _ => measurableSet_Ioc) t (fun _ _ => c.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le (le_add_of_nonneg_right s.pos.le),
    intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  rw [← w]
  exact setIntegral_mono_set (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall n) (Filter.Eventually.of_forall fun _ => @m _)
end
end Explicit.SieveBound
