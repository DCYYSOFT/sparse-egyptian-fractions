import LargeGaps.LossUnion
import LargeGaps.PoolError
namespace LargeGaps.Design
open Filter Finset Lines
open scoped Topology
noncomputable section
variable {h g m : ℕ} {L : Lines (Fin h)} {a b δ r u : ℝ} (D : Design L a b δ)

def centerError (i : Fin h) (v : SmoothLine) (N : ℕ) (p : Above D.w) :=
  L.testSquare D.w D.c a b (dropPrime N p.val (D.increment i p v N)) N (L.centered p.val i)

theorem increment_bound (i : Fin h) (v : ShortWeight m g r) :
    ∃ K : ℝ, 0 < K ∧ ∀ N (p : Above D.w), 1 < N → ∀ y, (∀ j, 0 ≤ y j) →
      |D.increment i p v.v N y| ≤ K := by
  obtain ⟨K,hk,k⟩ := tensor_bound _ _ (D.narrow_part 1)
  refine ⟨K,hk,?_⟩
  intro N p hn y hy
  have t := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have l := Real.log_nonneg (show (1:ℝ) ≤ p.val by exact_mod_cast p.property.1.pos)
  rw [increment,augment,extra_value,Fin.prod_univ_one,single_eq,abs_mul]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) (k _ (fun j => hy _))
  change |v.v.f (y i) - v.v.f (y i+Real.log p.val / Real.log N)| ≤ 1
  have x := v.range _ (hy i)
  have z := v.range _ (add_nonneg (hy i) (div_nonneg l t.le))
  rw [abs_le]
  constructor <;> linarith [x.1,x.2,z.1,z.2]

theorem center_limit (i : Fin h) (v : ShortWeight m g r) (hr : 0 < r)
    (hu : 0 < u) (room : 2*δ+2*r+u < 1) :
    Tendsto (fun N : ℕ => (∑ p ∈ cutoff D.w ⌊(N:ℝ)^u⌋₊, D.centerError i v.v N p) /
      D.total N) atTop (𝓝 0) := by
  obtain ⟨K,hk,k⟩ := D.increment_bound i v
  have dp := D.pos
  have z := D.ratio_limit (fun N : ℕ => ∑ p ∈ cutoff D.w ⌊(N:ℝ)^u⌋₊, D.centerError i v.v N p) 0
  rw [zero_div,mul_zero] at z
  apply z
  apply pool_error (r := 2*(δ+(1:ℝ)*r)) (by positivity) hu (by linarith)
    (multBase (Fin h)+1) h (K := (4+2*(h:ℝ))*K^2) (by positivity)
  filter_upwards [D.screen.isolated_eventually D.left (D.left.trans D.room),
    eventually_gt_atTop 1] with N hi hn p
  have t := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have l := Real.log_nonneg (show (1:ℝ) ≤ p.val by exact_mod_cast p.property.1.pos)
  have e := masked_bound D.screen (by simpa using Nat.le_of_succ_le D.wide)
    D.left.le D.room.le hn i p hi hk.le (k N p hn)
    (D.aug_narrow (single i) _ (v.v.cut_diff (div_nonneg l t.le) v.cut))
  simpa only [centerError,Fintype.card_fin,Nat.cast_one,mul_assoc] using e
end
end LargeGaps.Design
