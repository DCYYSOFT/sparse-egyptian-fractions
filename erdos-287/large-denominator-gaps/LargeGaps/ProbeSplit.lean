import LargeGaps.Probe
import LargeGaps.DyadicSplit
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section
variable {ψ : 𝓢(ℝ,ℂ)} {N X U : ℕ} (a b : ArithmeticFunction ℝ) (x : PrimitiveChar)

theorem probe_rect (h : closedWindow ψ N X) (le : U ≤ X) (cut : ∀ n ∈ Ioc U X, a n = 0) :
    probe ψ N X (a*b) x =
      bilinearBlock ψ N (Ioc 0 U) (Ioc 0 X) (afVal a) (afVal b) x := by
  rw [probe_mul a b x h]
  symm
  apply sum_subset (fun m u => mem_Ioc.mpr ⟨(mem_Ioc.mp u).1,(mem_Ioc.mp u).2.trans le⟩)
  intro m e no
  have z := cut m (mem_Ioc.mpr ⟨lt_of_not_ge fun t => no (mem_Ioc.mpr ⟨(mem_Ioc.mp e).1,t⟩),
    (mem_Ioc.mp e).2⟩)
  simp [afVal,z]

theorem probe_piece (h : closedWindow ψ N X) (j : ℕ) :
    bilinearBlock ψ N (piece (Ioc 0 U) j) (Ioc 0 X) (afVal a) (afVal b) x =
    bilinearBlock ψ N (piece (Ioc 0 U) j) (Ioc 0 (X/2^j)) (afVal a) (afVal b) x := by
  symm
  apply sum_congr rfl
  intro m hm
  have p := (piece_inside (s := Ioc 0 U) (fun i hi => (mem_Ioc.mp hi).1) j m hm).1
  apply sum_subset (fun n u => mem_Ioc.mpr ⟨(mem_Ioc.mp u).1,
    (mem_Ioc.mp u).2.trans (Nat.div_le_self _ _)⟩)
  intro n e no
  have l : X/2^j < n := lt_of_not_ge fun t => no (mem_Ioc.mpr ⟨(mem_Ioc.mp e).1,t⟩)
  have lt : X < m*n := by
    rw [mul_comm]
    exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by positivity)).mp l) (Nat.mul_le_mul_left _ p)
  exact mul_eq_zero_of_left (h _ lt) _

theorem probe_split (h : closedWindow ψ N X) (le : U ≤ X) (cut : ∀ n ∈ Ioc U X, a n = 0) :
    probe ψ N X (a*b) x =
      ∑ j ∈ range (Nat.log 2 U+1),
        bilinearBlock ψ N (piece (Ioc 0 U) j) (Ioc 0 (X/2^j)) (afVal a) (afVal b) x := by
  rw [probe_rect a b x h le cut]
  simp_rw [← probe_piece a b x h]
  exact split_sum (s := Ioc 0 U) (N := U) (fun _ m => mem_Ioc.mp m) _
end
end LargeGaps
