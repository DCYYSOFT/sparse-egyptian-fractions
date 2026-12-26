import LargeGaps.Reduction
namespace LargeGaps
open Finset

theorem distinct_outputs {d : ℕ} (T : Finset ℕ) (f : Fin d → ℕ → ℕ)
    (strict : ∀ j, StrictMono (f j)) (P : ℕ → Prop)
    (success : ∀ n ∈ T, ∃ j, P (f j n)) :
    ∃ X : Finset ℕ, T.card ≤ d * X.card ∧ ∀ x ∈ X, P x := by
  classical
  have h : ∀ n : T, ∃ j, P (f j n) := fun n => success _ n.property
  choose j hj using h
  let x (n : T) := f (j n) n
  let X := T.attach.image x
  refine ⟨X, ?_, ?_⟩
  · have hcard : T.attach.card ≤ ((univ : Finset (Fin d)) ×ˢ X).card := by
      apply card_le_card_of_injOn (fun n => (j n,x n))
      · exact fun n hn => mem_product.mpr ⟨mem_univ _,mem_image.mpr ⟨n,hn,rfl⟩⟩
      · intro n hn m hm eq
        obtain ⟨e,y⟩ := Prod.mk.inj eq
        unfold x at y
        rw [e] at y
        exact Subtype.ext ((strict _).injective y)
    simpa using hcard
  · intro y hy
    obtain ⟨n,_,rfl⟩ := mem_image.mp hy
    exact hj n

theorem count_lower {n d x g : ℕ} {κ b R : ℝ}
    (hg : 0 < g) (hb : 0 < b) (hd : 0 < d) (mass : κ ≤ n * (g*b))
    (cap : R * (d * (g*b)) ≤ κ) (fibres : n ≤ d*x) : R ≤ x := by
  have h : (n : ℝ) ≤ d * (x : ℝ) := by exact_mod_cast fibres
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < d * (g*b) by positivity)
  calc
    _ ≤ n * (g*b) := cap.trans mass
    _ ≤ (d * (x : ℝ)) * (g*b) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

end LargeGaps
