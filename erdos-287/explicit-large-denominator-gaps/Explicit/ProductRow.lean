import Explicit.WindowCount
namespace Explicit.Products
open Real Distribution SieveBound LargeGaps Finset
noncomputable section
variable {H M p : ℕ} {x : PrimitiveChar} {w : Window} {ws : List Window}

theorem product_row (h : 10000 ≤ H) (m : onset H ≤ M) (d : Clear (scale M) p)
    (c : p.Coprime x.q) (e : x.χ ≠ 1) (v : (x.q:ℝ) ≤ exp (Z (scale M)))
    (g : valid (scale M) w) (len : ws.length ≤ 2*10^70) (a b : ℕ) :
    ‖probeAt a b (coeff (w::ws)) x‖ ≤ (1+log b) *
      (exp (Z (scale M)/10000) * (2*b*exp (-Y (scale M)/3))) := by
  rw [coeff,mul_comm,probeAt_mul,sharpBlock]
  have t : ∑ i ∈ Ioc 0 b, (1:ℝ)/i ≤ 1+log b := by
    rw [show Ioc 0 b = Icc 1 b by ext;simp;omega]
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
      using harmonic_le_one_add_log b
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right t (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun n i => ?_
  have np := (mem_Ioc.mp i).1
  have k := window_count h m d c e v g (a/n) (b/n)
  rw [row_eq _ _ np,norm_mul]
  have y : ‖afVal (coeff ws) n * x.val n‖ ≤ exp (Z (scale M)/10000) := by
    rw [norm_mul,afVal,Complex.norm_of_nonneg (coeff_nn _ _)]
    exact (mul_le_of_le_one_right (coeff_nn _ _) (x.bound _)).trans
      ((coeff_bound _ _).trans (factorial_cost h m len))
  have l : ((b/n:ℕ):ℝ) ≤ (b:ℝ)/n := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr np)]
    exact_mod_cast Nat.div_mul_le_self b n
  refine (mul_le_mul y k (norm_nonneg _) (exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2)) (exp_pos _).le)
    (exp_pos _).le).trans_eq ?_
  ring
end
end Explicit.Products
