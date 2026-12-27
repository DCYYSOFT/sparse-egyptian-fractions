import Explicit.LongReduction
namespace Explicit.Distribution
open Real Finset LargeGaps SieveBound
noncomputable section
variable {H M A B R : ℕ} {l u : ℝ}

structure LongRange (N A B R : ℕ) : Prop where
  left : exp (10*Z N) ≤ A
  right : exp (10*Z N) ≤ B
  total : (A:ℝ)*B ≤ exp (log N + Z N/100)
  low : exp (Z N) ≤ R
  high : (R:ℝ) ≤ exp (log N/2 - 99*Z N)

theorem long_range (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (a : switch (scale M) < A) (b : switch (scale M) < B)
    (v : A*B ≤ 2*⌊u⌋₊) (p : exp (Z (scale M)) ≤ R) (q : R ≤ 2*maxLevel (scale M)) :
    LongRange (scale M) A B R := by
  have g := Z_lower h m
  have t : 2 ≤ exp (Z (scale M)/200) := by linarith [add_one_le_exp (Z (scale M)/200)]
  refine ⟨((Nat.floor_lt (exp_pos _).le).mp a).le,((Nat.floor_lt (exp_pos _).le).mp b).le,?_,p,?_⟩
  · obtain ⟨w,y,_⟩ := span_upper h m s
    have e : (A:ℝ)*B ≤ 2*(⌊u⌋₊:ℝ) := by exact_mod_cast v
    refine e.trans ((mul_le_mul t (Nat.floor_le (by linarith : 0 ≤ u)) (by positivity)
      (exp_pos _).le).trans ?_)
    conv_lhs => rhs;rw [← exp_log (by linarith : 0 < u)]
    rw [← exp_add,exp_le_exp]
    linarith
  · have e : (R:ℝ) ≤ 2*(maxLevel (scale M):ℝ) := by exact_mod_cast q
    refine e.trans ((mul_le_mul t (level_exp h m le_rfl) (by positivity) (exp_pos _).le).trans ?_)
    rw [← exp_add,exp_le_exp]
    linarith
end
end Explicit.Distribution
