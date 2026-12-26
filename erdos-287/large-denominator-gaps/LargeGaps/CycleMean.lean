import LargeGaps.FullCycle
import LargeGaps.TrimSquare
namespace LargeGaps.Lines
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w c n N T : ℕ} {L : Lines ι}
    {H : (ι → ℝ) → ℝ} {s : ℝ}

def selected (L : Lines ι) (w c : ℕ) (H : (ι → ℝ) → ℝ) (N n : ℕ) :=
  if n ≡ c [MOD modulus w] then sieveSum (L.eval n) H (Real.log N)⁻¹ ^ 2 else 0

theorem Screen.selected_eq (sc : L.Screen w c) (np : 0 < n) (hn : 1 < N)
    (hs : s ≤ 2) (h : narrow H s) :
    L.selected w c H N n = ∑ f : cutoff w (N^2) → Pick ι,
      if n ≡ c [MOD modulus w] ∧ hits (L.eval n) (cutoff w (N^2)) f then
        pairedCoeff H (Real.log N)⁻¹ f else 0 := by
  by_cases e : n ≡ c [MOD modulus w]
  · simpa only [selected,e,ite_true,true_and] using sc.trim_square e np hn hs h
  · simp [selected,e]

theorem Screen.cycle_mean (sc : L.Screen w c) (hn : 1 < N)
    (hs : s ≤ 2) (h : narrow H s) (period : modulus w * blanket (cutoff w (N^2)) ∣ T) :
    ∑ n ∈ Ioc 0 T, L.selected w c H N n =
      T/modulus w * signedMean false (cutoff w (N^2)) H (Real.log N)⁻¹ := by
  apply Eq.trans (sum_congr rfl (fun n m => sc.selected_eq (mem_Ioc.mp m).1 hn hs h))
  rw [sum_comm,signedMean,mul_sum]
  apply sum_congr rfl
  intro f _
  rw [← sum_filter,sum_const,nsmul_eq_mul,sc.cycle_event _ period,mul_assoc]
  rfl
end
end LargeGaps.Lines
