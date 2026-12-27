import Explicit.E1Merge
namespace Explicit.Distribution
open LargeGaps Real Finset Perron Design SieveBound
noncomputable section
variable {H M : ℕ} {l u : ℝ}

def logWeight (n : ℕ) : ℂ := (thetaWeight n:ℂ)

theorem prime_prefix (x : PrimitiveChar) (T : ℝ) :
    primeSum x.χ T = block (Ioc 0 ⌊T⌋₊) logWeight x := by
  rw [primeSum,sum_filter,block]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n.Prime <;> simp [logWeight,thetaWeight,h,PrimitiveChar.val,mul_comm]

theorem prime_block (x : PrimitiveChar) (s : l ≤ u) :
    primeInterval x l u = block (Ioc ⌊l⌋₊ ⌊u⌋₊) logWeight x := by
  rw [primeInterval,prime_prefix,prime_prefix,sub_eq_iff_eq_add',block,block,block]
  exact (sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono s)).symm

theorem logWeight_le (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    {n : ℕ} (a : n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊) : ‖logWeight n‖ ≤ 2*log (scale M) := by
  obtain ⟨p,t⟩ := s.scope h m s.ord le_rfl
  by_cases g : n.Prime
  · have b := log_le_log (Nat.cast_pos.mpr g.pos) ((Nat.le_floor_iff p.le).mp (mem_Ioc.mp a).2)
    rw [logWeight,thetaWeight,ite_eq_left g,Complex.norm_of_nonneg (log_natCast_nonneg _)]
    exact b.trans (by simpa only [Y_cube] using t.upper)
  · simp [logWeight,thetaWeight,g,log_natCast_nonneg]
end
end Explicit.Distribution
