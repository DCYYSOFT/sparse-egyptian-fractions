import Explicit.MeshReduction
namespace Explicit.Design
open Geometry Finset Real Mark
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable {a b : Label k}

def twoOrder (_h : a ≠ b) : Order k H 2 :=
  let e := Fintype.equivOfCardEq (α := Fin (H-2) ⊕ Fin 2) (β := Label k)
    (by have := D.large; have := D.size; simp [Label,Vertex];omega)
  let f := e.trans (Equiv.swap (e (.inr 0)) a)
  f.trans (Equiv.swap (f (.inr 1)) b)

theorem right_two (h : a ≠ b) :
    D.twoOrder h (.inr 0) = a ∧ D.twoOrder h (.inr 1) = b := by
  unfold twoOrder
  extract_lets e f
  have t : f (.inr 0) = a := by simp [f]
  have u : a ≠ f (.inr 1) := by rw [← t]; simp
  simp only [Equiv.trans_apply,t,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne u h,and_self]

def pairWeights (N : ℕ) (h : a ≠ b) : Weights ℕ where
  space := D.grid N
  w n := (D.removed l (D.twoOrder h) N n)^2
  nn _ _ := sq_nonneg _

set_option maxRecDepth 8192
theorem pair_raw (m : onset H ≤ M) (h : a ≠ b) (X Y : ℕ → ℝ)
    (u : ∀ n ∈ D.grid (scale M), X n ≠ 0 → rough (scale M) (D.F n a))
    (v : ∀ n ∈ D.grid (scale M), Y n ≠ 0 → rough (scale M) (D.F n b)) :
    (D.actual l m).W.raw (fun n => X n * Y n) =
      (D.pairWeights l (scale M) h).raw (fun n => X n * Y n) := by
  change (∑ n ∈ D.grid (scale M), (D.sieveSum l (scale M) n)^2 * (X n * Y n)) = _
  refine sum_congr rfl fun n g => ?_
  by_cases x : X n = 0
  · simp [x]
  by_cases y : Y n = 0
  · simp [y]
  have r : ∀ i, rough (scale M) (D.F n (D.twoOrder h (.inr i))) := by
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [(D.right_two h).1]; exact u n g x
    · rw [(D.right_two h).2]; exact v n g y
  rw [D.remove_rough l m _ r]
  rfl
end
end Explicit.Design
