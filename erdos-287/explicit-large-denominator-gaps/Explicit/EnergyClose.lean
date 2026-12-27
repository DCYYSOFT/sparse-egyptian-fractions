import Explicit.EnergyLower
namespace Explicit.Mark.RampData
open Real
noncomputable section
variable {j : ℕ} (r s : RampData)
theorem edge_pos : 0 < r.edge := eps_pos.trans r.valid
theorem reciprocal : 1/r.edge ≤ 101 ∧ 1/(r.edge-eps) ≤ 101 := by
  have h : 0 < r.edge-eps := sub_pos.mpr r.valid
  have b := (div_le_iff₀ h).mpr (by linarith [r.lower] : 1 ≤ 101*(r.edge-eps))
  exact ⟨(div_le_div_of_nonneg_left zero_le_one h (by linarith [eps_pos])).trans b,b⟩

theorem energy_close (p : 0 < j) (a : r.stretch = 1) (b : s.stretch = 1)
    (t : s.edge ≤ r.edge) :
    |pairEnergy j r s - 1/r.edge| ≤ 2/10^20 := by
  have v := r.energy_lower s p a b t
  have u := (r.pair_range s p).2
  rw [a] at u
  have y := r.edge_pos
  have z := s.edge_pos
  have h := sub_pos.mpr r.valid
  have q := mul_le_mul r.reciprocal.1 s.reciprocal.1 (by positivity) (by norm_num)
  have w := mul_le_mul r.reciprocal.1 r.reciprocal.2 (by positivity) (by norm_num)
  have e : 1/(r.edge-eps) = 1/r.edge + eps * (1/r.edge*(1/(r.edge-eps))) := by
    field_simp
    ring
  have f : (s.edge-eps)*(1/r.edge*(1/s.edge)) = 1/r.edge - eps*(1/r.edge*(1/s.edge)) := by
    field_simp
  rw [f] at v
  rw [e] at u
  unfold eps at v u w
  exact abs_le.mpr (by constructor <;> linarith only [q,w,v,u])
end
end Explicit.Mark.RampData
