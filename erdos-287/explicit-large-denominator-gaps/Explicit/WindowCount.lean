import Explicit.ShortPrime
namespace Explicit.Products
open Real Distribution SieveBound LargeGaps Finset
open scoped Classical
noncomputable section
variable {H M p : ℕ} {x : PrimitiveChar} {w : Window}

theorem window_count (h : 10000 ≤ H) (m : onset H ≤ M) (d : Clear (scale M) p)
    (c : p.Coprime x.q) (e : x.χ ≠ 1) (v : (x.q:ℝ) ≤ exp (Z (scale M)))
    (g : valid (scale M) w) (a b : ℕ) :
    ‖block (Ioc a b) (afVal (single w)) x‖ ≤ 2*b*exp (-Y (scale M)/3) := by
  let l := max w.left (a:ℝ)
  let u := min w.right (b:ℝ)
  have z : 0 < l := g.1.trans_le (le_max_left _ _)
  have f : block (Ioc a b) (afVal (single w)) x =
      ∑ n ∈ (Ioc a b).filter (accepts w), x.val n := by
    rw [block,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases t : accepts w n <;> simp [afVal,single,t]
  rw [f]
  by_cases t : l ≤ u
  · have y := z.trans_le t
    have i : (Ioc a b).filter (accepts w) = (Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime := by
      ext n
      simp only [mem_filter,mem_Ioc,accepts,Nat.floor_lt z.le,Nat.le_floor_iff y.le]
      simp only [l,u,
        max_lt_iff,le_min_iff,Nat.cast_lt,Nat.cast_le]
      tauto
    rw [i]
    refine (strip_count h m d c e v z (g.2.1.trans (log_le_log g.1 (le_max_left _ _)))
      ((log_le_log y (min_le_left _ _)).trans g.2.2) t).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (by norm_num)) (exp_pos _).le
  · have i : (Ioc a b).filter (accepts w) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro n y j
      obtain ⟨q,r⟩ := mem_Ioc.mp y
      exact t ((max_le j.2.1.le (Nat.cast_le.mpr q.le)).trans
        (le_min j.2.2 (Nat.cast_le.mpr r)))
    rw [i,sum_empty,norm_zero]
    positivity
end
end Explicit.Products
