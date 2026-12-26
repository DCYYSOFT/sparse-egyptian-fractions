import LargeGaps.SplitFour
import LargeGaps.Bundle
namespace LargeGaps
open Finset
open scoped SchwartzMap

def Region (f : 𝓢(ℝ, ℂ)) (P Z R₀ F : ℝ) (N : ℕ) (z : ℂ) : Prop :=
  ∃ (b A σ : ℝ) (r : ℕ) (M L X Y : Finset ℕ) (a : Quad → ℂ),
    |(-2*Real.pi)*b| ≤ 1 ∧ 0 < A ∧ |σ| = 1 ∧ 0 < r ∧
    2*(r:ℝ) ≤ R₀ ∧ 2*r*A ≤ F/Z ∧
    bounded M N ∧ bounded L N ∧ bounded X N ∧ bounded Y N ∧
    (∀ m ∈ M, (m:ℝ) ≤ P^2) ∧ (∀ x ∈ X, (x:ℝ) ≤ P/Z) ∧ (∀ y ∈ Y, (y:ℝ) ≤ P/Z) ∧
    (∀ m ∈ M, ∀ (D V U : Finset ℕ), D ⊆ L → V ⊆ X → U ⊆ Y →
      ∀ Q : ℕ, r*m ≤ Q → BoxSum f b A σ m Q D V U
        (∑ p ∈ D ×ˢ V ×ˢ U, a (m,p))) ∧
    z = ∑ i ∈ M ×ˢ L ×ˢ X ×ˢ Y, a i

theorem piece_sub (s : Finset ℕ) (j : ℕ) : piece s j ⊆ s := filter_subset _ _

theorem piece_bound {s : Finset ℕ} {N : ℕ} (h : bounded s N) (j : ℕ) :
    bounded (piece s j) N := fun i hi => h i (piece_sub s j hi)

theorem region_bound {f : 𝓢(ℝ, ℂ)} {P Z R₀ F : ℝ} {N : ℕ} {z : ℂ}
    (h : Region f P Z R₀ F N z) :
    ∃ v : Quad → ℝ, (∀ j, Dyadic f P Z R₀ F N (v j)) ∧ ‖z‖ ≤ ∑ j ∈ levels N, v j := by
  obtain ⟨b,A,σ,r,M,L,X,Y,a,hb,ap,hs,rp,up,c,hm,hl,hx,hy,m,x,y,u,rfl⟩ := h
  let inner (j : Quad) (n : ℕ) := ∑ p ∈ piece L j.2.1 ×ˢ piece X j.2.2.1 ×ˢ
    piece Y j.2.2.2, a (n,p)
  let v (j : Quad) := ∑ n ∈ piece M j.1, ‖inner j n‖
  refine ⟨v,fun j => ?_,?_⟩
  · by_cases e : (bins M L X Y j).Nonempty
    · obtain ⟨i,hi⟩ := e
      simp only [bins,mem_product] at hi
      refine Or.inr ⟨b,A,σ,2*r,2^j.1,2^j.2.1,2^j.2.2.1,2^j.2.2.2,r*(2*2^j.1),
        piece M j.1,piece L j.2.1,piece X j.2.2.1,piece Y j.2.2.2,inner j,
        hb,ap,hs,by positivity,by positivity,by positivity,by positivity,by positivity,
        by push_cast; exact le_of_eq (by ring),
        piece_inside (fun i hi => (hm i hi).1) _,piece_inside (fun i hi => (hl i hi).1) _,
        piece_inside (fun i hi => (hx i hi).1) _,piece_inside (fun i hi => (hy i hi).1) _,
        piece_bound hl _,piece_bound hx _,piece_bound hy _,?_,up,c,
        nonempty_scale (fun i hi => (hm i hi).1) m ⟨_,hi.1⟩,
        nonempty_scale (fun i hi => (hx i hi).1) x ⟨_,hi.2.2.1⟩,
        nonempty_scale (fun i hi => (hy i hi).1) y ⟨_,hi.2.2.2⟩,rfl⟩
      intro n hn
      exact u n (piece_sub M _ hn) _ _ _ (piece_sub _ _) (piece_sub _ _) (piece_sub _ _) _
        (Nat.mul_le_mul_left _ (piece_inside (fun i hi => (hm i hi).1) _ n hn).2.le)
    · left
      apply sum_eq_zero
      intro n hn
      have empty : piece L j.2.1 ×ˢ piece X j.2.2.1 ×ˢ piece Y j.2.2.2 = ∅ :=
        not_nonempty_iff_eq_empty.mp (fun ⟨p,hp⟩ => e ⟨(n,p),mem_product.mpr ⟨hn,hp⟩⟩)
      simp [inner,empty]
  · rw [split_four hm hl hx hy]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    unfold bins
    rw [sum_product]
    exact norm_sum_le _ _
end LargeGaps
