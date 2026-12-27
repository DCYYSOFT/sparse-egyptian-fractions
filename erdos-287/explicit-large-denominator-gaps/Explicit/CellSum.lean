import Explicit.MeshError
namespace Explicit.Products
open Finset Real
noncomputable section
variable {d N n : ℕ}

def full : Segment := ⟨1/10^70,2,le_rfl,by norm_num,le_rfl⟩
def layers (N d : ℕ) := List.replicate d (full.window N)
namespace Mesh
variable (g : Mesh)
def box (N : ℕ) {d : ℕ} (x : Fin d → g.cells) : List Window :=
  List.ofFn fun i => (g.cell (x i)).window N

theorem select_cell (v : 0 < log N) (h : n.Prime) (i : g.cells) :
    accepts ((g.cell i).window N) n ↔ g.index (coord N n) = i.val := by
  simp only [accepts,h,true_and,Segment.window,← point_coord v h,g.cell_mem]

theorem select_full (v : 0 < log N) (h : n.Prime) :
    accepts (full.window N) n ↔ g.index (coord N n) ∈ g.cells := by
  simp only [accepts,h,true_and,Segment.window,← point_coord v h,g.eligible,Set.mem_Ioc,full]

theorem full_sum (v : 0 < log N) (w : List Window) (n : ℕ) :
    ∑ i : g.cells, coeff ((g.cell i).window N :: w) n = coeff (full.window N :: w) n := by
  classical
  simp_rw [coeff_cons,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p u => ?_
  have h := Nat.prime_of_mem_primeFactors u
  simp_rw [g.select_cell v h,g.select_full v h]
  by_cases a : g.index (coord N p) ∈ g.cells
  · let j : g.cells := ⟨_,a⟩
    rw [ite_eq_left a,sum_eq_single j]
    · simp [j]
    · intro i _ t
      exact ite_eq_right (fun e => t (Subtype.ext e.symm))
    · simp
  · rw [ite_eq_right a]
    exact sum_eq_zero fun i _ => by rw [ite_eq_right (show g.index (coord N p) ≠ i.val from fun e => a (e.symm ▸ i.property))]

theorem box_sum (v : 0 < log N) (d n : ℕ) :
    ∑ x : Fin d → g.cells, coeff (g.box N x) n = coeff (layers N d) n := by
  classical
  induction d generalizing n with
  | zero => simp [box,layers]
  | succ d ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => ↥g.cells)),Fintype.sum_prod_type]
    simp only [box,Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
    rw [layers,List.replicate_succ,← g.full_sum v]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [coeff_cons]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => ih (n/p)
end Mesh
end
end Explicit.Products
