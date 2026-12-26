import LargeGaps.DiffMain
import LargeGaps.DiffRound
namespace LargeGaps.Design
open Filter Finset Lines
open scoped Topology
noncomputable section
variable {h : ℕ} {L : Lines (Fin h)} {a b δ r C : ℝ} (D : Design L a b δ)

theorem diff_ratio (i : Fin h) (v : SmoothLine) (hr : 0 < r)
    (hv : ∀ t, r ≤ t → v.f t = 0) (room : 2*(δ+r)<1) (hc : 0 ≤ C)
    (en : ∀ x : ℝ, 0 < x → lineEnergy (v.diff x) ≤ C*x^2) :
    D.DiffBound i v (2*(C+2)) := by
  obtain ⟨E,lim,round⟩ := D.diff_round i v hr hv room
  have jp := D.shape_ok.jpos
  have ip := D.shape_ok.ipos
  have bp := D.base_pos
  filter_upwards [D.diff_main i v hv room en,round,
    lim.eventually (gt_mem_nhds (mul_pos bp jp)),
    D.total_limit.eventually (lt_mem_nhds (half_lt_self (mul_pos bp ip))),
    D.probability,eventually_gt_atTop 1] with N hm hR he ht hp hn x hx
  have p := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have d := D.room
  have w := modulus_pos D.w
  have a1 := mul_le_mul_of_nonneg_left (hm x hx)
    (show 0 ≤ (b-a)/modulus D.w from div_nonneg (sub_nonneg.mpr d.le) (by positivity))
  have a2 := mul_le_mul_of_nonneg_right (hR x hx) (show 0 ≤ Real.log N ^ h / N by positivity)
  have a3 := mul_le_mul_of_nonneg_right he.le (sq_nonneg x)
  have a4 := mul_le_mul_of_nonneg_left ht.le
    (show 0 ≤ betaWeight δ h * (2*(C+2))*x^2 by have := D.beta_pos; positivity)
  rw [upperMean,div_le_iff₀ hp.1]
  apply le_of_mul_le_mul_right _ (show 0 < Real.log N ^ h / N by positivity)
  apply a2.trans
  have eq : betaWeight δ h * (2*(C+2))*x^2 * (D.base*fullI δ h/2) =
      D.base*oneJ δ h*(C+2)*x^2 := by unfold betaWeight; field_simp
  rw [eq] at a4
  apply le_trans _ (by simpa only [mul_assoc,mul_div_assoc] using a4)
  unfold base at *
  rw [add_mul]
  have e (s : ℝ) : (b-a)*N/modulus D.w * s * (Real.log N ^ h/N) =
      (b-a)/modulus D.w*(s*Real.log N ^ h) := by field_simp
  rw [e]
  convert add_le_add a1 a3 using 1 <;> ring
end
end LargeGaps.Design
