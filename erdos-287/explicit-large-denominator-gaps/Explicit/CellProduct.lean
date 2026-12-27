import Explicit.OrderedMass
namespace Explicit.Lattice
open Real Finset Products
noncomputable section
variable (g : Mesh) {m d : ℕ}

def selects (m : ℕ) (x : Fin d → g.cells) (y : Fin d → ℕ) : ℝ :=
  ∏ i, if g.index (y i/m) = (x i).val then 1 else 0

theorem cell_weight (i : ℕ) (z : g.cells) :
    (g.cell z).rho (i/m) = (if g.index (i/m) = z.val then 1 else 0) * (m:ℝ)/i := by
  unfold Segment.rho
  simp only [Set.indicator,g.cell_mem]
  split
  · rw [one_mul,one_div,inv_div]
  · simp

theorem part_ordered (p : 0 < m) (x : Fin d → g.cells) (r : ℕ) :
    part m (g.segments x) r = m * ordered d r (selects g m x) := by
  induction d generalizing r with
  | zero =>
    by_cases t : r = 0 <;> simp [Mesh.segments,part,ordered,selects,t]
  | succ d ih =>
    let z := fun i : Fin d => x i.succ
    have h : g.segments x = g.cell (x 0) :: g.segments z := by
      rw [Mesh.segments,List.ofFn_succ]
      rfl
    rw [h,part,ordered,mul_sum]
    refine sum_congr rfl fun i t => ?_
    let c : ℝ := if g.index (i/m) = (x 0).val then 1 else 0
    have e : (fun y : Fin d → ℕ => selects g m x (Fin.cons i y)) =
        (fun y => c * selects g m z y) := by
      funext y
      simp only [selects,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,c,z]
    rw [e,ordered_mul,cell_weight g i,ih]
    unfold c
    have u : (0:ℝ) < m := by exact_mod_cast p
    have v : (0:ℝ) < i := by exact_mod_cast (mem_Ioc.mp t).1
    field_simp

theorem selects_eq (m : ℕ) (x : Fin d → g.cells) (y : Fin d → ℕ) :
    selects g m x y = if ∀ i, g.index (y i/m) = (x i).val then 1 else 0 := by
  unfold selects
  split
  next h => simp [h]
  next h =>
    push Not at h
    obtain ⟨i,t⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_right t)
end
end Explicit.Lattice
