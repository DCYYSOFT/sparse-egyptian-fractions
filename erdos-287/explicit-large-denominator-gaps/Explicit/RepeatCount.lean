import Explicit.SquareCover
namespace Explicit.Design
open Real Geometry Products Finset
noncomputable section
variable {k H p M n : ℕ} (D : Design k H p)
open scoped Classical in
def repeats (N : ℕ) (a : Label k) :=
  (D.grid N).filter fun n => rough N (D.F n a) ∧ ¬Squarefree (D.F n a)

set_option maxRecDepth 8192 in
theorem repeat_count (m : onset H ≤ M) (a : Label k) :
    ((D.repeats (scale M) a).card:ℝ) ≤
      2*(scale M*exp ((H:ℝ)^6))/((scale M:ℝ)^(1/10^70:ℝ)) := by
  classical
  let N := scale M
  let T := (N:ℝ)^(1/10^70:ℝ)
  let X := N*exp ((H:ℝ)^6)
  have y : (0:ℝ) < N := Distribution.scale_pos D.large m
  have z : 0 < T := by unfold T;positivity
  have e : (D.repeats N a).card ≤ (squareCover T ⌊X⌋₊).card := by
    apply card_le_card_of_injOn (fun n => D.F n a)
    · intro n i
      obtain ⟨g,u,v⟩ := mem_filter.mp i
      refine covered (D.positive n a) (Nat.le_floor (D.image_upper m (mem_filter.mp g).1 a).le) ?_ v
      intro q j
      have t : (0:ℝ) < q := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors j).pos
      unfold T
      rw [← log_lt_log_iff (by positivity) t,log_rpow y]
      exact (lt_div_iff₀ (D.log_pos_scale m)).mp (u q j)
    · intro n _ r _ t
      change D.S.slope a*n + D.S.value D.r a = D.S.slope a*r + D.S.value D.r a at t
      exact Nat.eq_of_mul_eq_mul_left (D.S.slope_pos a) (Nat.add_right_cancel t)
  exact (Nat.cast_le.mpr e).trans ((square_cover_bound z _).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.floor_le (by unfold X;positivity : 0 ≤ X)) (by norm_num)) z.le))
end
end Explicit.Design
