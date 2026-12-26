import LargeGaps.WindowCover
import LargeGaps.SmoothError
namespace LargeGaps.Design
open Finset Filter Route Lines
open scoped SchwartzMap
noncomputable section
variable {h m g N T : ℕ} {L : Lines (Fin h)} {a b δ r t : ℝ}
  (D : Design L a b δ) (e : Order h 2) (v : ShortWeight m g r) (F : WindowCover a b t)

include D in
theorem window_cycle (ht : t < a) (hn : 0 < N) (P : ℕ) :
    ∃ T : ℕ, 0 < T ∧ inCycle F.ψ N T ∧ D.common N P T := by
  obtain ⟨T,large,q⟩ := D.common_exists N P ⌈(b+t)*N⌉₊
  refine ⟨T,by omega,?_,q⟩
  intro n nz
  obtain ⟨l,u⟩ := F.supp _ nz
  have np : (0:ℝ) < N := by positivity
  have lp := (lt_div_iff₀ np).mp (lt_of_lt_of_le (sub_pos.mpr ht) l)
  rw [zero_mul] at lp
  have up := ((div_le_iff₀ np).mp u).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr large.le))
  exact ⟨by exact_mod_cast lp,by exact_mod_cast up⟩

theorem sharp_bound (hn : 0 < N) (cyc : inCycle F.ψ N T) :
    L.sumSquare D.w D.c a b (D.augment e v.v) N ≤ (D.smoothSum e v F.ψ N T).re := by
  let H := D.augment e v.v
  let z := fun n : ℕ => L.selected D.w D.c H N n * (F.ψ ((n:ℝ)/N)).re
  have hit (n : ℕ) (u : n ∈ sample D.w D.c a b N) : (F.ψ ((n:ℝ)/N)).re = 1 := by
    obtain ⟨l,r⟩ := (mem_window D.left.le (D.left.trans D.room).le).mp (mem_filter.mp u).1
    exact F.one _ ⟨(le_div_iff₀ (by positivity)).mpr l.le,(div_le_iff₀ (by positivity)).mpr r⟩
  have sub : sample D.w D.c a b N ⊆ Ioc 0 T := by
    intro n u
    have nz : F.ψ ((n:ℝ)/N) ≠ 0 := fun h => by simpa [h] using hit n u
    have j := cyc n (by simpa using nz)
    exact mem_Ioc.mpr (by exact_mod_cast j)
  rw [smoothSum,Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change _ ≤ ∑ n ∈ Ioc 0 T, z n
  have nn (n : ℕ) : 0 ≤ z n := by
    apply mul_nonneg _ (F.nn _)
    unfold selected
    split <;> positivity
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f := z) (fun n _ _ => nn n))
  exact le_of_eq (sum_congr rfl fun n u => by
    simp [z,selected,(mem_filter.mp u).2,hit n u,H])
end
end LargeGaps.Design
