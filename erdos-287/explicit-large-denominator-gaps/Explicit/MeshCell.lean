import Explicit.Mesh
namespace Explicit.Products.Mesh
open Real Finset
noncomputable section
variable (g : Mesh)

theorem fraction {d : ℕ} (p : 0 < d) (h : d ∣ g.den) (k : ℕ) :
    g.right (k*(g.den/d)) = (k:ℝ)/d := by
  have q := g.dp
  have j : (0:ℝ) < d := Nat.cast_pos.mpr p
  rw [right,Nat.cast_mul,Nat.cast_div h j.ne']
  field_simp

theorem start : g.right (g.den/10^70) = 1/10^70 := by
  simpa only [one_mul,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using
    g.fraction (by positivity) g.aligned 1

theorem stop : g.right (2*g.den) = 2 := by
  rw [right,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ g.dp.ne']

theorem aligned_mark (n : ℕ) (x : ℝ) : g.snap x ≤ n/10000 ↔ x ≤ n/10000 := by
  have j : 10000 ∣ g.den := (show 10000 ∣ (10:ℕ)^70 by norm_num).trans g.aligned
  have t := g.snap_le (n*(g.den/10000)) x
  rw [g.fraction (by decide) j] at t
  norm_num at t
  exact t

theorem stable (i : Entry) (x : ℝ) :
    Mark.lower i < g.snap x ∧ g.snap x ≤ Mark.upper i ↔ Mark.lower i < x ∧ x ≤ Mark.upper i := by
  simp only [Mark.lower,Mark.upper,← not_le,g.aligned_mark]

theorem eligible (x : ℝ) : g.index x ∈ g.cells ↔ 1/10^70 < x ∧ x ≤ 2 := by
  rw [cells,mem_Ioc,← not_le,g.index_le,g.index_le,g.start,g.stop,not_le]

theorem mono {i j : ℕ} (h : i ≤ j) : g.right i ≤ g.right j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) g.dp.le

def cell (i : g.cells) : Segment where
  a := g.right (i.val-1)
  b := g.right i.val
  low := g.start.ge.trans (g.mono (Nat.le_sub_one_of_lt (mem_Ioc.mp i.property).1))
  ord := g.mono (Nat.sub_le _ _)
  high := (g.mono (mem_Ioc.mp i.property).2).trans_eq g.stop

theorem cell_mem (i : g.cells) (x : ℝ) :
    x ∈ Set.Ioc (g.cell i).a (g.cell i).b ↔ g.index x = i.val := by
  have h := (mem_Ioc.mp i.property).1
  change g.right (i.val-1) < x ∧ x ≤ g.right i.val ↔ _
  rw [← not_le,← g.index_le,← g.index_le]
  omega
end
end Explicit.Products.Mesh
