import Explicit.SmoothScale
namespace Explicit.Mark
open Real Finset MeasureTheory
noncomputable section
theorem moved_cap (R : Fin 2 → RampData) (i : Fin 2) (t : ℝ)
    {j : ℕ} (p : 0 < j) (w : ∀ x, (R x).stretch = 1) :
    (∏ x, movedMass R j i t x) ≤ 101*(R i).shiftEnergy j t := by
  have a (x) : pairEnergy j (R x) (R x) ≤ 101 :=
    ((R x).pair_range (R x) p).2.trans (by rw [w];exact (R x).reciprocal.2)
  have b (x) : 0 ≤ (R x).shiftEnergy j t := integral_nonneg fun _ => sq_nonneg _
  rw [Fin.prod_univ_two]
  have z : i = 0 ∨ i = 1 := by omega
  rcases z with rfl|rfl
  · rw [mul_comm]
    simpa only [movedMass,moved,show (1:Fin 2) ≠ 0 by decide,ite_false,ite_true,
      pairEnergy,RampData.shiftEnergy,sq] using mul_le_mul_of_nonneg_right (a 1) (b 0)
  · simpa only [movedMass,moved,Fin.zero_ne_one,ite_false,ite_true,
      pairEnergy,RampData.shiftEnergy,sq] using mul_le_mul_of_nonneg_right (a 0) (b 1)
end
end Explicit.Mark
