import LargeGaps.Output
namespace LargeGaps
open Finset

def label {k : ℕ} (j : ℕ) (r : Fin k) := j*k+r.val+1
def groupOf (k i : ℕ) := (i-1)/k

theorem group_mono (k : ℕ) : Monotone (groupOf k) :=
  fun _ _ h => Nat.div_le_div_right (Nat.sub_le_sub_right h 1)

theorem group_label {k : ℕ} (j : ℕ) (r : Fin k) : groupOf k (label j r) = j := by
  have p : 0 < k := Nat.zero_lt_of_lt r.isLt
  unfold groupOf label
  rw [Nat.add_sub_cancel,add_comm (j*k),Nat.add_mul_div_right _ _ p,Nat.div_eq_of_lt r.isLt,
    zero_add]

theorem label_bounds {k g j : ℕ} (hj : j < g) (r : Fin k) :
    0 < label j r ∧ label j r < g*k+1 := by
  have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at h
  unfold label
  omega

theorem labels_ordered {k i j : ℕ} (h : i < j) (r t : Fin k) : label i r < label j t := by
  by_contra! he
  have l := group_mono k he
  rw [group_label,group_label] at l
  exact h.not_ge l

namespace Frame
noncomputable def outputs (s : Frame) (u : ℕ) : Fin (s.E.card+1) → ℕ → ℕ :=
  Fin.cases (motive := fun _ => ℕ → ℕ) id (fun j => s.Out u (s.E.equivFin.symm j).val)

theorem Root.outputs_strict {s : Frame} {u : ℕ} (r : s.Root u) :
    ∀ j, StrictMono (s.outputs u j) := by
  intro j
  induction j using Fin.cases with
  | zero => exact strictMono_id
  | succ i => exact r.increasing (s.E.equivFin.symm i).property

theorem output_exists {s : Frame} {u n : ℕ} {P : ℕ → Prop}
    {e} (he : e ∈ s.E) (ok : P (s.Out u e n)) : ∃ j, P (s.outputs u j n) := by
  refine ⟨(s.E.equivFin ⟨e,he⟩).succ,?_⟩
  simpa [outputs] using ok
end Frame
end LargeGaps
