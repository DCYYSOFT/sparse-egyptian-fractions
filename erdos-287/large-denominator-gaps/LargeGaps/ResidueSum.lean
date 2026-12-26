import LargeGaps.BoxSum
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

def residue {q : ℕ} [NeZero q] (f : 𝓢(ℝ, ℂ)) (b A σ : ℝ) (m : ℕ)
    (c : ZMod q) (u v : ℕ → ℂ) (l x y : ℕ) : ℂ :=
  if x.Coprime q then
    if y.Coprime q then
      (u x * amp f b A σ m (l,x) y) *
        (v y * ZMod.stdAddChar (c*(l:ZMod q)*(x:ZMod q)⁻¹*(y:ZMod q)⁻¹))
    else 0
  else 0

theorem residue_sum {q : ℕ} [NeZero q] (f : 𝓢(ℝ, ℂ)) (b A σ : ℝ) (m Q : ℕ)
    (c : ZMod q) (u v : ℕ → ℂ) (D V U : Finset ℕ)
    (hm : m ∣ q) (hq : q ≤ Q) (unit : IsUnit c)
    (un : ∀ x ∈ V, ‖u x‖ ≤ 1) (vn : ∀ y ∈ U, ‖v y‖ ≤ 1) :
    BoxSum f b A σ m Q D V U
      (∑ p ∈ D ×ˢ V ×ˢ U, residue f b A σ m c u v p.1 p.2.1 p.2.2) := by
  refine ⟨q,inferInstance,hm,hq,(D ×ˢ V).filter (fun i => i.2.Coprime q),
    U.filter (fun i => i.Coprime q),fun i => c*i.1*(i.2:ZMod q)⁻¹,fun y => (y:ZMod q)⁻¹,
    c,fun i => u i.2,v,filter_subset _ _,filter_subset _ _,unit,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [mul_assoc,ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr
      (mem_filter.mp hi).2),mul_one]
  · intro y hy
    exact ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr (mem_filter.mp hy).2)
  · intro i hi
    exact un _ (mem_product.mp (mem_filter.mp hi).1).2
  · exact fun y hy => vn _ (mem_filter.mp hy).1
  · simp only [sum_filter,sum_product,residue]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro x _
    split <;> simp_all
end
end LargeGaps
