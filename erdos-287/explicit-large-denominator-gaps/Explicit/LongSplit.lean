import Explicit.Supported
namespace Explicit.Distribution
open Real Finset LargeGaps SieveBound
noncomputable section
variable {N : ℕ} {a b : ArithmeticFunction ℝ}

def band (N l r k : ℕ) (a b : ArithmeticFunction ℝ) (x : PrimitiveChar) :=
  sharpBlock (piece (Ioc (switch N) r) k) (Ioc (switch N) (r/2^k)) (afVal a) (afVal b) l r x

theorem long_split (i : Supported N a) (j : Supported N b)
    (l r : ℕ) (x : PrimitiveChar) :
    probeAt l r (a*b) x = ∑ k ∈ range (Nat.log 2 r + 1), band N l r k a b x := by
  rw [probeAt_mul,sharpBlock]
  trans sharpBlock (Ioc (switch N) r) (Ioc 0 r) (afVal a) (afVal b) l r x
  · symm
    unfold sharpBlock
    apply sum_subset (fun m t => mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp t).1,
      (mem_Ioc.mp t).2⟩)
    intro m t v
    have e : m ≤ switch N := le_of_not_gt fun g => v (mem_Ioc.mpr ⟨g,(mem_Ioc.mp t).2⟩)
    simp [afVal,i.zero m e]
  have w : bounded (Ioc (switch N) r) r := fun m t =>
    ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp t).1,(mem_Ioc.mp t).2⟩
  rw [sharpBlock,split_sum w]
  refine sum_congr rfl fun k _ => ?_
  unfold band sharpBlock
  refine sum_congr rfl fun m t => ?_
  have e := (piece_inside (fun y u => (w y u).1) k m t).1
  symm
  apply sum_subset
  · intro n u
    obtain ⟨f,g⟩ := mem_filter.mp u
    obtain ⟨q,s⟩ := mem_Ioc.mp f
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) q,
      s.trans (Nat.div_le_self _ _)⟩,g⟩
  intro n u v
  obtain ⟨_,g⟩ := mem_filter.mp u
  have d : n ≤ r/2^k := (Nat.le_div_iff_mul_le (by positivity)).mpr
    ((Nat.mul_le_mul_left n e).trans ((mul_comm n m).le.trans g.2))
  have z : n ≤ switch N := le_of_not_gt fun t => v (mem_filter.mpr ⟨mem_Ioc.mpr ⟨t,d⟩,g⟩)
  simp [afVal,j.zero n z]
end
end Explicit.Distribution
