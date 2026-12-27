import Explicit.SliceLimit
namespace Explicit.Lattice
open Real Finset Products
noncomputable section
variable {m r : ℕ} (v : Segment)

def part (m : ℕ) : List Segment → ℕ → ℝ
  | [], r => if r = 0 then m else 0
  | w::ws, r => ∑ i ∈ Ioc 0 r, (w.rho (i/m)*part m ws (r-i))/m

theorem slice_zero (m : ℕ) (ws : List Segment) {t : ℝ} (h : 1 ≤ t) :
    slice m v ws t = 0 := by
  induction ws generalizing t with
  | nil =>
    rw [slice,Segment.rho,Set.indicator_of_notMem]
    intro e
    linarith [e.1,v.pos]
  | cons w ws ih =>
    rw [slice]
    refine sum_eq_zero fun i _ => ?_
    rw [ih (h.trans (le_add_of_nonneg_right (by positivity))),mul_zero,zero_div]

theorem part_one (p : 0 < m) (r : ℕ) :
    part m [v] r = v.rho (r/m) := by
  by_cases a : r = 0
  · subst r
    simp [part,Segment.rho,not_lt_of_ge v.pos.le]
  rw [part,sum_eq_single_of_mem r (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero a,le_rfl⟩)]
  · rw [Nat.sub_self,part,ite_eq_left rfl,
      mul_div_cancel_right₀ _ (Nat.cast_pos.mpr p : (0:ℝ) < m).ne']
  · intro i t e
    have y := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (mem_Ioc.mp t).2 e)
    rw [part,ite_eq_right y,mul_zero,zero_div]

theorem slice_part (p : 0 < m) (ws : List Segment) (b : r ≤ m) :
    slice m v ws (1-r/m) = part m (ws ++ [v]) r := by
  induction ws generalizing r with
  | nil => rw [slice,sub_sub_cancel,List.nil_append,part_one v p]
  | cons w ws ih =>
    rw [slice,List.cons_append,part]
    have z : Ioc 0 r ⊆ Ioc 0 (2*m) := Ioc_subset_Ioc le_rfl (by omega)
    trans ∑ i ∈ Ioc 0 r, (w.rho (i/m)*slice m v ws (1-r/m+i/m))/m
    · symm
      refine sum_subset z fun i t h => ?_
      have u : r < i := lt_of_not_ge fun e => h (mem_Ioc.mpr ⟨(mem_Ioc.mp t).1,e⟩)
      have q := div_le_div_of_nonneg_right (Nat.cast_le.mpr u.le)
        (Nat.cast_nonneg (α := ℝ) m)
      rw [slice_zero v m ws (by linarith : 1 ≤ 1-(r:ℝ)/m+i/m),mul_zero,zero_div]
    · refine sum_congr rfl fun i t => ?_
      have e : 1-(r:ℝ)/m+i/m = 1-((r-i:ℕ):ℝ)/m := by
        rw [Nat.cast_sub (mem_Ioc.mp t).2];ring
      rw [e,ih ((Nat.sub_le _ _).trans b)]
end
end Explicit.Lattice
