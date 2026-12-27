import Explicit.BlockCap
import Explicit.Marked
namespace Explicit
open Finset
noncomputable section
def capMix (j : Freq) : ℝ :=
  (if j = 0 then 0.3067553 else 0.98316)/(26*132.235) + 0.000001

theorem flat_rate (j : Freq) :
    capMix j + rates.charge j (rates.s j^2) ≤ 0.000291 +
      major j * 0.003879 := by
  rw [Envelope.charge_cap]
  change capMix j + (sigma j ^ 2 / 4 +
    (if j = 0 then 0.075*sigma j^2 else major j * sigma j)) ≤ _
  by_cases e : j = 0
  · simp only [e,capMix,sigma,ite_true]
    have a : 0 ≤ major 0 := by unfold major; positivity
    linarith
  · simp only [capMix,sigma,ite_eq_right e]
    linarith

theorem fees_bound {f : Freq → ℝ} (h : ∀ j, f j ≤ capMix j) :
    ∑ j, (f j + rates.charge j (rates.s j^2)) ≤ 0.02949 := by
  refine (sum_le_sum (s := univ) (fun j _ => (add_le_add (h j) le_rfl).trans (flat_rate j))).trans ?_
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← sum_mul,major,
    ← sum_div,← Nat.cast_sum,cap_total]
  norm_num
end
end Explicit
