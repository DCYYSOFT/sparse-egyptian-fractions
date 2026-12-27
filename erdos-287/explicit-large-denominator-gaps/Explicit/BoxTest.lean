import Explicit.BoxOrder
namespace Explicit.Mark
open Real Finset Products
noncomputable section
variable {α β : Type*} [DecidableEq β] {f : α → β} {d n N : ℕ}

theorem alt_image (h : Function.Injective f) (j : ℕ) (s : ℝ) (S : Finset α) (x : β → ℝ) :
    alt j s (S.image f) x = alt j s S (x ∘ f) := by
  unfold alt
  rw [powerset_image,sum_image (image_injective h).injOn]
  refine sum_congr rfl fun T _ => ?_
  rw [card_image_of_injective _ h,sum_image h.injOn]
  rfl

theorem test_image (h : Function.Injective f) (j : ℕ) (i : Entry) (S : Finset α) (x : β → ℝ) :
    testAt j i (S.image f) x = testAt j i S (x ∘ f) := by
  classical
  rw [testAt,testAt,alt_image h,alt_image h,multiplicity,multiplicity,filter_image,
    card_image_of_injective _ h]
  rfl

variable (g : Mesh) (j : ℕ) (Φ : (Entry → ℝ) → ℝ)
def boxValue (x : Fin d → g.cells) := Φ (fun i => testAt j i univ (g.sample x))
def snapped (N n : ℕ) := Φ (fun i => testAt j i n.primeFactors (g.snap ∘ coord N))

theorem box_value (v : 0 < log N) (x : Fin d → g.cells) (s : Squarefree n)
    (e : coeff (g.box N x) n ≠ 0) :
    boxValue g j Φ x = snapped g j Φ N n := by
  obtain ⟨f,a,b,c⟩ := g.order_box v x s e
  unfold boxValue snapped
  congr 1
  funext i
  rw [← b,test_image a,show g.sample x = (g.snap ∘ coord N) ∘ f from funext c]

theorem box_identity (v : 0 < log N) (s : Squarefree n)
    (h : ∀ q ∈ n.primeFactors, accepts (full.window N) q) (d : ℕ) :
    (∑ x : Fin d → g.cells, boxValue g j Φ x * coeff (g.box N x) n) / d.factorial =
      if n.primeFactors.card = d then snapped g j Φ N n else 0 := by
  have z : (d.factorial:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  trans (snapped g j Φ N n * ∑ x : Fin d → g.cells, coeff (g.box N x) n) / d.factorial
  · rw [mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    by_cases e : coeff (g.box N x) n = 0
    · simp [e]
    rw [box_value g j Φ v x s e]
  rw [g.box_sum v,layer_count N d s h]
  split
  · rw [mul_div_cancel_right₀ _ z]
  · simp
end
end Explicit.Mark
