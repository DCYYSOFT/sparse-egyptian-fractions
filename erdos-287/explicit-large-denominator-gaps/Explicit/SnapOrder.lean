import Explicit.CellProduct
namespace Explicit.Lattice
open Real Finset Products Mark
noncomputable section
set_option maxRecDepth 8192
variable (o : Observable) (g : Mesh) (j : ℕ) {m d : ℕ}

def coords (m : ℕ) (y : Fin d → ℕ) (i : Fin d) := (y i:ℝ)/m
def good (m : ℕ) (y : Fin d → ℕ) := ∀ i, 1/10^70 < coords m y i
open scoped Classical in
def held (m : ℕ) (y : Fin d → ℕ) :=
  if good m y then o.eval (fun i => testAt j i univ (g.snap ∘ coords m y)) else 0

theorem unique_cell (p : 0 < m) (y : Fin d → ℕ) (b : ∑ i, y i = m) :
    ∑ x : Fin d → g.cells, boxValue g j o.eval x * selects g m x y = held o g j m y := by
  classical
  simp_rw [selects_eq]
  unfold held
  split
  next h =>
    have u (i : Fin d) : g.index (y i/m) ∈ g.cells := by
      have a : y i ≤ m := (single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq b
      have t : (0:ℝ) < m := Nat.cast_pos.mpr p
      exact (g.eligible _).mpr ⟨h i,(div_le_one t).mpr (Nat.cast_le.mpr a) |>.trans (by norm_num)⟩
    let x : Fin d → g.cells := fun i => ⟨_,u i⟩
    rw [sum_eq_single x]
    · rw [ite_eq_left (show ∀ i, g.index (y i/m) = (x i).val from fun i => rfl),mul_one]
      rfl
    · intro z _ e
      rw [ite_eq_right (show ¬∀ i, g.index (y i/m) = (z i).val from
        fun k => e (funext fun i => Subtype.ext (k i).symm)),mul_zero]
    · simp
  next h =>
    refine sum_eq_zero fun x _ => ?_
    have q : ¬∀ i, g.index (y i/m) = (x i).val := by
      intro e
      apply h
      intro i
      exact ((g.eligible _).mp ((e i).symm ▸ (x i).property)).1
    rw [ite_eq_right q,mul_zero]

theorem held_mass (p : 0 < m) (d : ℕ) :
    boxMass o g j m d = m * ordered d m (held o g j m) / d.factorial := by
  have e := ordered_congr d m (fun y => ∑ x : Fin d → g.cells,
    boxValue g j o.eval x * selects g m x y) (held o g j m)
    (fun y _ b => unique_cell o g j p y b)
  rw [ordered_sum _ _ _ (fun x y => boxValue g j o.eval x * selects g m x y)] at e
  rw [boxMass,← e,mul_sum]
  apply congrArg (fun z : ℝ => z / d.factorial)
  exact sum_congr rfl fun x _ => by rw [ordered_mul,part_ordered g p,mul_left_comm]
end
end Explicit.Lattice
