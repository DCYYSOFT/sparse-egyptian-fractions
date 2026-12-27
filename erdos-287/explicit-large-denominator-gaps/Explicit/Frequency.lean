import Explicit.Corr
import Explicit.Drift
namespace Explicit
open Finset
noncomputable section

structure Envelope where
  c : Freq → ℝ
  s : Freq → ℝ
  pos : ∀ j, 0 < s j
  low : ∀ j ∈ modes, 0.017 ≤ c j
  high : ∀ j ∈ modes, s j ≤ 0.0051
  block : ∀ j ∈ modes, ‖hat (marker startSet) j‖ ≤ c j

namespace Envelope
variable (E : Envelope)
def slope (j : Freq) := E.s j / (2*E.c j)
def fee (j : Freq) (v : ℝ) :=
  if j = 0 then 0.075*v else E.slope j * E.c j ^ 2 + E.c j / (2*E.s j) * v

theorem slopes (j : Freq) (m : j ∈ modes) : 0 ≤ E.slope j ∧ E.slope j ≤ 0.15 := by
  have p := E.pos j
  have h := E.low j m
  have q : 0 < E.c j := by linarith
  unfold slope
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [E.high j m])⟩

theorem nonzero_cost {S : Finset Vertex} (a : independent S) (U : Freq → ℂ) :
    ∑ j ∈ modes, corr (hat (marker S) j) (U j) ≤
      (∑ j ∈ modes, E.fee j (‖U j‖^2)) + (if S.card = 7 then 0 else 0.37) := by
  have t := drift_paid a E.c E.slope E.block E.slopes
  have b (j : Freq) (m : j ∈ modes) :
      corr (hat (marker S) j) (U j) ≤ E.slope j * ‖hat (marker S) j‖^2 +
        (E.fee j (‖U j‖^2) - E.slope j * E.c j ^ 2) := by
    rw [fee,ite_eq_right (mem_erase.mp m).1,add_sub_cancel_left]
    exact corr_tangent _ _ (by linarith [E.low j m]) (E.pos j)
  apply le_trans (sum_le_sum b)
  rw [sum_add_distrib,sum_sub_distrib]
  linarith

theorem marker_cost {S : Finset Vertex} (a : independent S) (U : Freq → ℂ) :
    ∑ j, corr (hat (marker S) j) (U j) ≤
      (U 0).re + G * deficit S + ∑ j, E.fee j (‖U j‖^2) := by
  rw [← add_sum_erase _ _ (mem_univ 0),← add_sum_erase _ (fun j => E.fee j (‖U j‖^2)) (mem_univ 0)]
  have u := E.nonzero_cost a U
  unfold modes at u
  rw [show E.fee 0 (‖U 0‖^2) = 0.075*‖U 0‖^2 by simp [fee]]
  linarith [marker_zero_cost a (U 0)]
end Envelope
end
end Explicit
