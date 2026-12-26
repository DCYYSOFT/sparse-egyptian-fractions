import LargeGaps.LocalMeans
import LargeGaps.CenterLimit
import LargeGaps.PrimeBudget
namespace LargeGaps.Design
open Filter Finset Lines
open scoped Topology
noncomputable section
variable {h m g : ℕ} {L : Lines (Fin h)} {a b δ r u C : ℝ} (D : Design L a b δ)

def DiffBound (i : Fin h) (v : SmoothLine) (C : ℝ) :=
  ∀ᶠ N in atTop, ∀ x : ℝ, 0 < x → D.upperMean i (v.diff x) N ≤ betaWeight δ h*C*x^2

theorem loss_passage (hw : 2*h ≤ D.w) (i : Fin h) (v : ShortWeight m g r)
    (hr : 0 < r) (hu : 0 < u) (room : 2*δ+2*r+u < 1)
    (cut : spacing δ h * 2^scaleCount h ≤ u) (hc : 0 ≤ C)
    (diff : D.DiffBound i v.v C) (η : ℝ) (he : 0 < η) :
    ∀ᶠ N in atTop, D.upperMean i v.v N - D.rawMean i u v.v N ≤
      betaWeight δ h * (8*C) * u^2 + η := by
  filter_upwards [D.loss_union i v.v hu cut, D.probability, prime_budget hw hu,
    (D.center_limit i v hr hu room).eventually (gt_mem_nhds he),diff,eventually_gt_atTop 1]
    with N h1 hp h2 h3 h4 hn
  let P := cutoff D.w ⌊(N:ℝ)^u⌋₊
  apply h1.trans
  apply le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (fun p _ => D.marked_compare i p v.v hn)) hp.1.le)
  rw [sum_add_distrib,add_div,add_comm]
  apply add_le_add _ h3.le
  have bp := D.beta_pos
  apply le_trans _ (show betaWeight δ h*C*(8*u^2) ≤ betaWeight δ h*(8*C)*u^2 by
    exact le_of_eq (by ring))
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [sum_div,mul_sum]
  apply sum_le_sum
  intro p _
  have pp : (h:ℝ) < p.val := by exact_mod_cast (Nat.le_of_succ_le D.wide).trans_lt p.property.2
  have xp := Real.log_pos (show (1:ℝ)<p.val by exact_mod_cast p.property.1.one_lt)
  have np := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  rw [div_right_comm,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h4 _ (div_pos xp np)) (sub_pos.mpr pp).le
end
end LargeGaps.Design
