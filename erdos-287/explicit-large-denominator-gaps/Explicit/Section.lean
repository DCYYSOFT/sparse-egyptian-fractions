import Explicit.MassTheorem
namespace Explicit
open Geometry Finset LargeGaps
noncomputable section
variable {k H d p : ℕ}
abbrev Order (k H d : ℕ) := Fin (H-d) ⊕ Fin d ≃ Label k

def join (e : Order k H d) (r : Fin (H-d) → ℝ) (s : Fin d → ℝ) (a : Label k) :=
  Sum.elim r s (e.symm a)

@[simp] theorem join_left (e : Order k H d) (r : Fin (H-d) → ℝ) (s : Fin d → ℝ)
    (i : Fin (H-d)) : join e r s (e (.inl i)) = r i := by simp [join]
@[simp] theorem join_right (e : Order k H d) (r : Fin (H-d) → ℝ) (s : Fin d → ℝ)
    (i : Fin d) : join e r s (e (.inr i)) = s i := by simp [join]

theorem join_id (e : Order k H d) (r : Label k → ℝ) (h : ∀ i, r (e (.inr i)) = 0) :
    join e (fun i => r (e (.inl i))) 0 = r := by
  funext a
  obtain ⟨i,rfl⟩ := e.surjective a
  cases i <;> simp [h]

theorem join_total (e : Order k H d) (r : Fin (H-d) → ℝ) (s : Fin d → ℝ) :
    Slice.total (join e r s) = Slice.total r + Slice.total s := by
  unfold Slice.total
  rw [← e.sum_comp (join e r s), Fintype.sum_sum_type]
  simp

namespace Design
variable (D : Design k H p) (l : 1940400 ≤ Real.log H)
def sectionAt (e : Order k H d) (r : Fin (H-d) → ℝ) := D.tailIntegral l (join e r 0)

theorem section_narrow (e : Order k H d) : narrow (D.sectionAt l e) delta := by
  intro r _ u
  have a : Slice.total (join e r 0) < delta := lt_of_not_ge fun h => u (D.tail_zero l h)
  rw [join_total] at a
  simpa [Slice.total] using a.le

def oneOrder (a : Label k) : Order k H 1 :=
  let e := Fintype.equivOfCardEq (α := Fin (H-1) ⊕ Fin 1) (β := Label k)
    (by have := D.large; have := D.size; simp [Label,Vertex];omega)
  e.trans (Equiv.swap (e (.inr 0)) a)

theorem right_one (a : Label k) (i : Fin 1) : D.oneOrder a (.inr i) = a := by
  rw [Subsingleton.elim i 0]
  simp [oneOrder]
end Design
end
end Explicit
