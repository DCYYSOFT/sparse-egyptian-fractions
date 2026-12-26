import LargeGaps.SectionSum
namespace LargeGaps.Design
open Finset
noncomputable section
variable {h d : ℕ}

theorem order_exists (j : Fin d → Fin h) (hj : Function.Injective j) :
    ∃ e : Order h d, ∀ i, e (.inr i) = j i := by
  classical
  let R := Set.range j
  let E := Equiv.ofInjective j hj
  let C := {i : Fin h // i ∉ R}
  let U := Equiv.sumCompl (fun i : Fin h => i ∈ R)
  have hc : Fintype.card C = h-d := by
    have t := Fintype.card_congr U
    have s : Fintype.card {i : Fin h // i ∈ R} = d := by
      exact (Fintype.card_congr E).symm.trans (Fintype.card_fin _)
    rw [Fintype.card_sum,Fintype.card_fin,s] at t
    change d + Fintype.card C = h at t
    omega
  let B : Fin (h-d) ≃ C := Fintype.equivOfCardEq ((Fintype.card_fin _).trans hc.symm)
  exact ⟨((Equiv.sumCongr B E).trans (Equiv.sumComm _ _)).trans U,fun _ => rfl⟩

theorem one_order (i : Fin h) : ∃ e : Order h 1, e (.inr 0) = i := by
  obtain ⟨e,u⟩ := order_exists (fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim ..)
  exact ⟨e,u 0⟩

theorem pair_order (i j : Fin h) (hij : i ≠ j) :
    ∃ e : Order h 2, e (.inr 0) = i ∧ e (.inr 1) = j := by
  let f := fun k : Fin 2 => if k = 0 then i else j
  have h : Function.Injective f := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [f,hij,hij.symm]
  obtain ⟨e,u⟩ := order_exists f h
  exact ⟨e,u 0,u 1⟩

def single (i : Fin h) : Order h 1 := (one_order i).choose
theorem single_eq (i : Fin h) : single i (.inr 0) = i := (one_order i).choose_spec

def pair (i j : Fin h) (ne : i ≠ j) : Order h 2 := (pair_order i j ne).choose
theorem pair_eq (i j : Fin h) (ne : i ≠ j) :
    pair i j ne (.inr 0) = i ∧ pair i j ne (.inr 1) = j := (pair_order i j ne).choose_spec
end
end LargeGaps.Design
