import Explicit.MarkCount
import Explicit.ControlLines
namespace Explicit.Mark.ShortChoice
open Real Finset
noncomputable section
variable (w : ShortChoice)
theorem factor_range : 0 ≤ w.massFactor ∧ w.massFactor ≤ 2 := by
  unfold massFactor
  split
  · norm_num
  next h =>
    have u : 5 ≤ w.j.val := le_of_not_gt (fun t => h (Or.inr t))
    obtain ⟨a,b,_⟩ := Lattice.band_data u
    have p : 0 < lower w.j := by linarith
    have t := (supported w.j).2.2.2
    have f : 1 ≤ upper w.j/lower w.j := (le_div_iff₀ p).mpr (by linarith)
    have g : upper w.j/lower w.j ≤ 3 := (div_le_iff₀ p).mpr (by linarith)
    exact ⟨log_nonneg f,(log_le_sub_one_of_pos (by linarith : 0 < upper w.j/lower w.j)).trans
      (by linarith)⟩

theorem energy_target {j : ℕ} (v : 0 < j) :
    |w.massFactor*w.baseEnergy j - w.target| ≤ 4/10^20 := by
  rw [w.target_eq,← mul_sub,abs_mul,abs_of_nonneg w.factor_range.1]
  exact (mul_le_mul w.factor_range.2 (w.base_close v) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

theorem base_bound {j : ℕ} (v : 0 < j) : |w.baseEnergy j| ≤ 101 := by
  obtain ⟨a,b⟩ := (w.leftLine 0).pair_range (w.rightLine 0) v
  rw [baseEnergy,abs_of_nonneg a]
  exact b.trans (w.leftLine 0).reciprocal.2
end
end Explicit.Mark.ShortChoice
