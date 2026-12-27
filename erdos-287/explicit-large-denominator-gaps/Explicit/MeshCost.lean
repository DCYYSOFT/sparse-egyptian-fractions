import Explicit.MeshCell
namespace Explicit.Products.Mesh
open Real Finset
noncomputable section
variable (g : Mesh)

theorem cell_count : (g.cells.card:ℝ) ≤ exp (10^202) := by
  have h : g.cells.card ≤ 2*g.den := by rw [cells,Nat.card_Ioc];exact Nat.sub_le _ _
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul exp_one_gt_two.le g.small (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  norm_num

theorem layer_count {d : ℕ} (e : d ≤ 2*10^70) :
    (Fintype.card (Fin d → g.cells):ℝ) ≤ exp (10^280) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) g.cell_count d).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  have t : (d:ℝ) ≤ 2*10^70 := by exact_mod_cast e
  rw [show 280 = 140+140 from rfl,pow_add]
  linarith only [t]

theorem mesh_count :
    (∑ d ∈ Icc 2 (2*10^70), (Fintype.card (Fin d → g.cells):ℝ)) ≤ exp (10^300) := by
  refine (sum_le_sum (fun d i => g.layer_count (mem_Icc.mp i).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have t : (Icc 2 (2*10^70:ℕ)).card ≤ 2*10^70+1 := by
    rw [Nat.card_Icc];exact Nat.sub_le _ _
  have y : ((Icc 2 (2*10^70:ℕ)).card:ℝ) ≤ exp (10^280) := by
    refine (Nat.cast_le.mpr t).trans ?_
    push_cast
    refine le_trans ?_ (add_one_le_exp ((10:ℝ)^280))
    rw [show 280 = 140+140 from rfl,pow_add]
    norm_num
  refine (mul_le_mul_of_nonneg_right y (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  rw [show 280 = 140+140 from rfl,show 300 = 150+150 from rfl,pow_add,pow_add]
  norm_num

open scoped Classical in
theorem marks_fixed (N F : ℕ) (i : Entry) :
    (F.primeFactors.filter fun q =>
      Mark.lower i < g.snap (coord N q) ∧ g.snap (coord N q) ≤ Mark.upper i).card =
      Mark.count N F i := by
  classical
  simp only [g.stable,Mark.count]
end
end Explicit.Products.Mesh
