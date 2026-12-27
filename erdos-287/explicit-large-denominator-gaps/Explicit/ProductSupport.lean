import Explicit.ProductRoom
namespace Explicit.Products
open Real Distribution SieveBound LargeGaps Finset
noncomputable section
variable {H M : ℕ} {w : Window} {ws : List Window}

theorem coeff_eq (w : Window) : coeff [w] = single w := by simp [coeff]

theorem product_zero (h : 10000 ≤ H) (m : onset H ≤ M) (v : valid (scale M) w)
    (ws : List Window) (n : ℕ) (a : n ≤ switch (scale M)) : coeff (w::ws) n = 0 := by
  classical
  have e : (n:ℝ) ≤ w.left := (Nat.cast_le.mpr a).trans
    ((Nat.floor_le (exp_pos _).le).trans ((le_log_iff_exp_le v.1).mp (valid_floor h m v)))
  rw [coeff_cons]
  apply sum_eq_zero
  intro p t
  obtain ⟨i,_,b,_⟩ := mem_filter.mp t
  obtain ⟨_,d,z⟩ := Nat.mem_primeFactors.mp i
  exact (b.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero z) d)).trans e)).elim

theorem product_support (h : 10000 ≤ H) (m : onset H ≤ M) (v : valid (scale M) w)
    (a : (w::ws).length ≤ 2*10^70) : Supported (scale M) (coeff (w::ws)) := by
  refine ⟨product_zero h m v ws,?_⟩
  intro S X b _
  have z := Z_lower h m
  have e (n : ℕ) : ‖afVal (coeff (w::ws)) n‖ ≤ exp (Z (scale M)/100) := by
    rw [afVal,Complex.norm_of_nonneg (coeff_nn _ _)]
    exact (coeff_bound _ _).trans ((factorial_cost h m a).trans (exp_le_exp.mpr (by linarith)))
  have g : S ⊆ Ioc 0 X := fun n t => mem_Ioc.mpr (b n t)
  have t := card_le_card g
  rw [Nat.card_Ioc,Nat.sub_zero] at t
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq,mul_pow,sq_sqrt (Nat.cast_nonneg X)]
  refine (sum_le_sum (fun n (_ : n ∈ S) => pow_le_pow_left₀ (norm_nonneg _) (e n) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t) (sq_nonneg _)
end
end Explicit.Products
