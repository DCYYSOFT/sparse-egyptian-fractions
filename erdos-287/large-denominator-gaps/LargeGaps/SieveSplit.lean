import LargeGaps.Design
import LargeGaps.RoughDivisor
namespace LargeGaps
open Finset ArithmeticFunction
noncomputable section
variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq η]

def off (e : ι ⊕ κ ≃ η) (F : η → ℕ) (i : ι) := F (e (.inl i))
def onSet (e : ι ⊕ κ ≃ η) (F : η → ℕ) (j : κ) := F (e (.inr j))

theorem square_split (e : ι ⊕ κ ≃ η) (F : η → ℕ) (g : (ι → ℕ) → ℝ) (k : (κ → ℕ) → ℝ) :
    ∑ d ∈ squareTuples F, g (off e d)*k (onSet e d) =
      (∑ r ∈ squareTuples (off e F), g r) * ∑ s ∈ squareTuples (onSet e F), k s := by
  rw [sum_mul_sum,← sum_product']
  apply sum_bij (fun d _ => (off e d,onSet e d))
  · intro d h
    have u := Fintype.mem_piFinset.mp h
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => u (e (.inl i))),
      Fintype.mem_piFinset.mpr (fun j => u (e (.inr j)))⟩
  · intro d _ d' _ h
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl l => exact congrFun (congrArg Prod.fst h) l
    | inr l => exact congrFun (congrArg Prod.snd h) l
  · rintro ⟨r,s⟩ m
    obtain ⟨a,b⟩ := mem_product.mp m
    refine ⟨fun i => Sum.elim r s (e.symm i),?_,?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [Equiv.symm_apply_apply]
      cases j with
      | inl l => exact Fintype.mem_piFinset.mp a l
      | inr l => exact Fintype.mem_piFinset.mp b l
    · apply Prod.ext <;> funext i <;> simp [off,onSet]
  · intros; rfl

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq η] [Fintype ι] [Fintype κ] [Fintype η] in
theorem square_sieve (N n : ℕ) (v : ℝ → ℝ) :
    ∑ d ∈ n.divisors.filter Squarefree, (moebius d:ℝ)*v (Real.log d/Real.log N) =
      sieveValue N n v := by
  apply sum_subset (filter_subset _ _)
  intro d hd hn
  have e : ¬Squarefree d := fun h => hn (mem_filter.mpr ⟨hd,h⟩)
  simp [moebius_eq_zero_of_not_squarefree e]

theorem sieve_split (e : ι ⊕ κ ≃ η) (F : η → ℕ) (N : ℕ)
    (H : (η → ℝ) → ℝ) (G : (ι → ℝ) → ℝ) (v : ℝ → ℝ)
    (h : ∀ d ∈ squareTuples F, H (fun i => Real.log (d i)/Real.log N) =
      G (fun i => Real.log (off e d i)/Real.log N) *
        ∏ j, v (Real.log (onSet e d j)/Real.log N)) :
    sieveSum F H (Real.log N)⁻¹ = sieveSum (off e F) G (Real.log N)⁻¹ *
      ∏ j, sieveValue N (onSet e F j) v := by
  let k := fun d : κ → ℕ => ∏ j, (moebius (d j):ℝ)*v (Real.log (d j)/Real.log N)
  have a : ∑ d ∈ squareTuples (onSet e F), k d = ∏ j, sieveValue N (onSet e F j) v := by
    simp_rw [← square_sieve]
    exact (prod_univ_sum (fun j => (onSet e F j).divisors.filter Squarefree)
      (fun _ d => (moebius d:ℝ)*v (Real.log d/Real.log N))).symm
  rw [← a,sieveSum,sieveSum,← square_split]
  apply sum_congr rfl
  intro d hd
  unfold realCoeff k
  simp_rw [inv_mul_eq_div]
  rw [h d hd,← e.prod_comp (fun i => (moebius (d i):ℝ)),Fintype.prod_sum_type,
    prod_mul_distrib,mul_mul_mul_comm]
  rfl
end
end LargeGaps
