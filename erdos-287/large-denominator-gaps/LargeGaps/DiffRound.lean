import LargeGaps.DiffEnergy
import LargeGaps.LossPassage
namespace LargeGaps.Design
open Filter Finset Lines
open scoped Topology
noncomputable section
variable {h : ℕ} {L : Lines (Fin h)} {a b δ r : ℝ} (D : Design L a b δ)

theorem diff_round (i : Fin h) (v : SmoothLine) (hr : 0 < r)
    (hv : ∀ t, r ≤ t → v.f t = 0) (room : 2*(δ+r)<1) :
    ∃ E : ℕ → ℝ, Tendsto (fun N : ℕ => E N * Real.log N ^ h / N) atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, 0 < x →
        let H := D.augment (single i) (v.diff x)
        L.sumSquare D.w D.c a b H N ≤
          (b-a)*N/modulus D.w * signedMean false (cutoff D.w (N^2)) H (Real.log N)⁻¹ + E N*x^2 := by
  obtain ⟨K,hk,k⟩ := tensor_bound _ _ (D.narrow_part 1)
  obtain ⟨C,hc,c⟩ := v.diff_size
  have dp := D.pos
  let Q := fun N : ℕ => ⌊(N:ℝ)^(2*(δ+r))⌋₊
  let d := multBase (Fin h)+1
  let E := fun N => 2*(K*C)^2*(Q N*(1+Real.log (Q N))^d)
  refine ⟨E,normalized_error (by positivity) room d h (2*(K*C)^2) (by positivity) E ?_,?_⟩
  · filter_upwards [eventually_gt_atTop 1] with N hn
    have l : 1 ≤ Q N := Nat.le_floor (by simpa using Real.one_le_rpow (show (1:ℝ) ≤ N by exact_mod_cast hn.le) (show 0 ≤ 2*(δ+r) by positivity))
    have z := Real.log_nonneg (show (1:ℝ) ≤ Q N by exact_mod_cast l)
    change |E N| ≤ E N
    exact (abs_of_nonneg (by unfold E; positivity)).le
  filter_upwards [D.screen.isolated_eventually D.left (D.left.trans D.room),eventually_gt_atTop 1]
    with N hi hn x hx H
  have bound : ∀ y, (∀ j, 0 ≤ y j) → |H y| ≤ K*(C*x) := by
    intro y hy
    dsimp only [H]
    rw [augment,extra_value,
      Fin.prod_univ_one,single_eq,abs_mul]
    exact mul_le_mul (k _ (fun j => hy _)) (c x hx _) (abs_nonneg _) hk.le
  have h0 : narrow H (δ+r) := by simpa using D.aug_narrow (single i) _ (v.cut_diff hx.le hv)
  apply sub_le_iff_le_add'.mp
  apply (le_abs_self _).trans
  apply (D.screen.sample_bound D.left.le D.room.le hi H (Real.log N)⁻¹).trans
  apply (mul_le_mul_of_nonneg_left (paired_total _ bound h0 hn) (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold E Q d
  exact le_of_eq (by ring)
end
end LargeGaps.Design
