import Explicit.LongSplit
namespace Explicit.Distribution
open Real Finset LargeGaps SieveBound
noncomputable section
variable {H M R : ℕ} {l u : ℝ} {a b : ArithmeticFunction ℝ} {I : Finset PrimitiveChar}

theorem band_shell (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (i : Supported (scale M) a) (j : Supported (scale M) b) (k : ℕ)
    (w : ∀ x ∈ I, R ≤ 2*x.q ∧ x.q ≤ R)
    (p : exp (Z (scale M)) ≤ R) (q : R ≤ 2*maxLevel (scale M)) :
    ∑ x ∈ I, ‖band (scale M) ⌊l⌋₊ ⌊u⌋₊ k a b x‖ / x.q ≤
      scale M * exp (-9*Z (scale M)/10) := by
  let S := piece (Ioc (switch (scale M)) ⌊u⌋₊) k
  let T := Ioc (switch (scale M)) (⌊u⌋₊/2^k)
  change ∑ x ∈ I, ‖sharpBlock S T _ _ _ _ x‖ / x.q ≤ _
  rcases S.eq_empty_or_nonempty with e|⟨y,t⟩
  · simp [sharpBlock,e];positivity
  rcases T.eq_empty_or_nonempty with e|⟨z,r⟩
  · simp [sharpBlock,e];positivity
  have g (n : ℕ) (v : n ∈ Ioc (switch (scale M)) ⌊u⌋₊) :
      0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp v).1
  have f : bounded S (2*2^k) := fun n v =>
    ⟨g n (mem_filter.mp v).1,(piece_inside g k n v).2.le⟩
  have o : bounded T (⌊u⌋₊/2^k) := fun n v =>
    ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp v).1,(mem_Ioc.mp v).2⟩
  have d := (mem_Ioc.mp (mem_filter.mp t).1).1.trans_le (f y t).2
  have e := (mem_Ioc.mp r).1.trans_le (o z r).2
  have c : 2*2^k*(⌊u⌋₊/2^k) ≤ 2*⌊u⌋₊ := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  exact supported_shell h m i j (Nat.floor_mono s.ord) f o (long_range h m s d e c p q) w
end
end Explicit.Distribution
