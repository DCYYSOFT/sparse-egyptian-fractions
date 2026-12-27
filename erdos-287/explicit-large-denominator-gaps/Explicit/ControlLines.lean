import Explicit.GuardTiny
namespace Explicit.Mark.ShortChoice
open Geometry Real Finset Design
noncomputable section
variable (w : ShortChoice)

theorem left_data : 1/101 ≤ w.left-eps ∧ w.left ≤ 0.486451750 :=
  short_data w.j (by unfold left;split <;> simp)
theorem right_data : 1/101 ≤ w.right-eps ∧ w.right ≤ 0.486451750 :=
  short_data w.j (Or.inr rfl)

def leftLine (_ : Fin 1) := shortLine w.left w.left_data.1 (w.left_data.2.trans (by norm_num))
def rightLine (_ : Fin 1) := shortLine w.right w.right_data.1 (w.right_data.2.trans (by norm_num))

theorem control_radius :
    radius w.leftLine + radius w.rightLine + w.top ≤ 0.4999998 := by
  simp only [radius,Fin.sum_univ_one,leftLine,rightLine,shortLine,div_one,delta]
  linarith only [w.support]

def baseEnergy (j : ℕ) := pairEnergy j (w.leftLine 0) (w.rightLine 0)
def massFactor := if w.square ∨ w.j.val < 5 then 1 else log (upper w.j/lower w.j)

theorem target_eq : w.target = w.massFactor*(1/w.left) := by
  unfold target main massFactor left
  by_cases a : w.square = true <;> by_cases b : w.j.val < 5 <;> simp [a,b,div_eq_mul_inv]

theorem base_close {j : ℕ} (a : 0 < j) : |w.baseEnergy j - 1/w.left| ≤ 2/10^20 := by
  apply (w.leftLine 0).energy_close (w.rightLine 0) a rfl rfl
  change w.right ≤ w.left
  unfold right left
  split
  · exact le_rfl
  exact (supported w.j).2.1
end
end Explicit.Mark.ShortChoice
