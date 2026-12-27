import Explicit.ProductHead
namespace Explicit.Products
open Real Distribution SieveBound LargeGaps Finset
noncomputable section
variable {H M p : ℕ} {l u : ℝ} {w t : Window} {ws : List Window} {I : Finset PrimitiveChar}

theorem e1_product (h : 10000 ≤ H) (m : onset H ≤ M) (d : Clear (scale M) p)
    (s : Span H (scale M) l u) (g : valid (scale M) w) (j : valid (scale M) t)
    (len : (w::t::ws).length ≤ 2*10^70)
    (v : ∀ x ∈ I, p.Coprime x.q ∧ x.χ ≠ 1 ∧ x.q ≤ maxLevel (scale M)) :
    ∑ x ∈ I, conductorWeight H x.q * ‖probeAt ⌊l⌋₊ ⌊u⌋₊ (coeff (w::t::ws)) x‖ ≤
      scale M * exp (-Z (scale M)/10) := by
  have a : (t::ws).length ≤ 2*10^70 := (Nat.le_succ _).trans len
  have b : ∀ x ∈ I, x.q ≤ maxLevel (scale M) := fun x i => (v x i).2.2
  obtain ⟨r,q⟩ := level_range h m
  refine Distribution.merge h m q b _ (fun _ _ => norm_nonneg _) ?_ ?_ ?_
  · have y := product_support (ws := []) h m g (by simp)
    rw [coeff_eq] at y
    rw [coeff]
    refine (long_total h m s y (product_support h m j a) ?_).trans ?_
    · exact fun x i => ⟨(lt_of_not_ge (mem_filter.mp i).2).le,b x (mem_filter.mp i).1⟩
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [Z_lower h m])) (by positivity)
  · refine second h m s r (level_le h m le_rfl) b _ fun n _ => ?_
    rw [afVal,Complex.norm_of_nonneg (coeff_nn _ _)]
    exact (coeff_bound _ _).trans ((factorial_cost h m len).trans
      (le_mul_of_one_le_left (exp_pos _).le (by norm_num)))
  · exact product_head h m d s g a fun x i =>
      ⟨(v x (mem_filter.mp i).1).1,(v x (mem_filter.mp i).1).2.1,(mem_filter.mp i).2⟩
end
end Explicit.Products
