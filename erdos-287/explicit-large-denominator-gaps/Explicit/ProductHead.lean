import Explicit.ProductRow
namespace Explicit.Products
open Real Distribution SieveBound LargeGaps Finset
noncomputable section
variable {H M p : ℕ} {l u : ℝ} {w : Window} {ws : List Window} {I : Finset PrimitiveChar}

theorem product_head (h : 10000 ≤ H) (m : onset H ≤ M) (d : Clear (scale M) p)
    (s : Span H (scale M) l u) (g : valid (scale M) w) (len : ws.length ≤ 2*10^70)
    (v : ∀ x ∈ I, p.Coprime x.q ∧ x.χ ≠ 1 ∧ (x.q:ℝ) ≤ exp (Z (scale M))) :
    ∑ x ∈ I, conductorWeight H x.q * ‖probeAt ⌊l⌋₊ ⌊u⌋₊ (coeff (w::ws)) x‖ ≤
      scale M * exp (-Y (scale M)/5) := by
  refine head_small h m I (fun x t => (v x t).2.2) _ ?_
  intro x t
  obtain ⟨c,e,f⟩ := v x t
  refine (product_row h m d c e f g len _ _).trans ?_
  have z := Z_lower h m
  have b : 1+log ⌊u⌋₊ ≤ 2*exp (Z (scale M)/10000) := by
    linarith [span_log h m s,log_small h m]
  have a := (Nat.floor_le (s.scope h m s.ord le_rfl).1.le).trans (s.hi.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (power_saving h m)) (Nat.cast_nonneg _)))
  have y := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)) (exp_pos (-Y (scale M)/3)).le)
    (exp_pos (Z (scale M)/10000)).le
  refine (mul_le_mul b y (by positivity) (by positivity)).trans ?_
  have q : 4 ≤ exp (Z (scale M)/100) := by linarith [tiny_const h m]
  have r := mul_le_mul_of_nonneg_right q (exp_pos
    (3*(Z (scale M)/10000)-Y (scale M)/3)).le
  have k : Z (scale M) ≤ Y (scale M)/20 := by
    refine le_trans ?_ (head_room h m)
    exact le_mul_of_one_le_left (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) H])
  rw [← exp_add] at r
  have j := r.trans (exp_le_exp.mpr (by linarith :
    Z (scale M)/100 + (3*(Z (scale M)/10000)-Y (scale M)/3) ≤ -Y (scale M)/4))
  rw [sub_eq_add_neg,exp_add,show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,← neg_div] at j
  linarith only [mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α := ℝ) (scale M))]
end
end Explicit.Products
