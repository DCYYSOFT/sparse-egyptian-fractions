import Explicit.BandShell
namespace Explicit.Distribution
open Real Finset LargeGaps SieveBound
noncomputable section
variable {H M : ℕ} {l u : ℝ} {a b : ArithmeticFunction ℝ} {I : Finset PrimitiveChar}

theorem band_sum (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (i : Supported (scale M) a) (j : Supported (scale M) b) (k : ℕ)
    (v : ∀ x ∈ I, exp (Z (scale M)) ≤ x.q ∧ x.q ≤ maxLevel (scale M)) :
    ∑ x ∈ I, ‖band (scale M) ⌊l⌋₊ ⌊u⌋₊ k a b x‖ / x.q ≤
      ((Nat.log 2 (scale M):ℝ)+1) * (scale M * exp (-9*Z (scale M)/10)) := by
  let J := range (Nat.log 2 (scale M)+1)
  let g := fun x : PrimitiveChar => Nat.log 2 x.q
  have maps : ∀ x ∈ I, g x ∈ J := fun x t => mem_range.mpr (Nat.lt_succ_of_le
    (Nat.log_mono_right ((v x t).2.trans (level_range h m).2)))
  rw [← sum_fiberwise_of_maps_to maps]
  refine (sum_le_sum (g := fun _ => scale M * exp (-9*Z (scale M)/10)) ?_).trans_eq ?_
  · intro n _
    let K := I.filter fun x => g x = n
    have w (x : PrimitiveChar) (t : x ∈ K) : 2*2^n ≤ 2*x.q ∧ x.q ≤ 2*2^n := by
      obtain ⟨_,rfl⟩ := mem_filter.mp t
      refine ⟨Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 x.pos.ne'),?_⟩
      simpa only [g,pow_succ'] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.q).le
    rcases K.eq_empty_or_nonempty with e|⟨x,t⟩
    · change ∑ x ∈ K, _ ≤ _
      rw [e,sum_empty]
      positivity
    have y := v x (mem_filter.mp t).1
    exact band_shell h m s i j k w (y.1.trans (Nat.cast_le.mpr (w x t).2))
      ((w x t).1.trans (Nat.mul_le_mul_left 2 y.2))
  · simp [J]
end
end Explicit.Distribution
