import LargeGaps.Allowance
import LargeGaps.TwoInputs
namespace LargeGaps
open Filter Design MeasureTheory
noncomputable section

theorem joint_input : JointInput := by
  intro m g h r δ a b L D _ rl ru first second v e ε he
  have p : 0 ≤ twoK δ h * lineEnergy v.v ^ 2 := by
    unfold twoK
    rw [← D.aug_energy e v.v]
    exact integral_nonneg fun _ => sq_nonneg _
  have nn : 0 ≤ twoK δ h / fullI δ h * lineEnergy v.v ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_nonneg p D.shape_ok.ipos.le
  obtain ⟨t,ht,ta,z⟩ := cover_margin D.room D.left nn he
  let F := cover_window D.room ht
  obtain ⟨η,K,pos,u⟩ := D.joint_upper e v F ta (by linarith) ru first second
  have s := (D.smooth_limit e v F.ψ ru pos K).eventually (gt_mem_nhds (z F))
  exact (u.and s).mono fun _ ⟨x,y⟩ => x.trans y.le

theorem count_from_distribution (dist : WindowDistribution) : TheoremOne :=
  count_from_two dist joint_input

theorem gaps_from_distribution (dist : WindowDistribution) : Target :=
  reduction (count_from_distribution dist)
end
end LargeGaps
