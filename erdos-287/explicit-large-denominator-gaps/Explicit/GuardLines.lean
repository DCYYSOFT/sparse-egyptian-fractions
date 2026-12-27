import Explicit.RampSize
import Explicit.SheetBound
namespace Explicit.Mark
open Real Design Finset
noncomputable section
def guardLine : RampData :=
  ⟨1,10^70,by unfold eps;norm_num,le_rfl,by norm_num,le_rfl⟩
def shortLine (x : ℝ) (h : 1/101 ≤ x-eps) (v : x ≤ 1) : RampData :=
  ⟨x,1,h,v,le_rfl,by norm_num⟩
def guardLines (r : RampData) : Fin 2 → RampData := ![guardLine,r]

theorem short_data (j : Entry) {x : ℝ} (q : x = s j ∨ x = z j) :
    1/101 ≤ x-eps ∧ x ≤ 0.486451750 := by
  have t : (first j:ℝ) ≤ 486451750 := by exact_mod_cast (intervals j).2.2.1
  have b : s j ≤ 0.486451750 := by unfold s;linarith
  rcases q with rfl|rfl
  · exact ⟨(ramp_support j).2,b⟩
  exact ⟨(ramp_support j).1,(supported j).2.1.trans b⟩

theorem guard_radius (r : RampData) (v : r.edge ≤ 0.486451750) :
    radius (guardLines r) + radius (guardLines r) ≤ 0.98 := by
  have e := div_le_self r.edge_pos.le r.base
  norm_num [radius,guardLines,Fin.sum_univ_two,guardLine,delta]
  linarith

theorem guard_energy {j : ℕ} (p : 0 < j) (r : RampData) (u : r.stretch = 1) :
    (∏ i, pairEnergy j (guardLines r i) (guardLines r i)) ≤ 10^79 := by
  have a := guardLine.pair_range guardLine p
  have b := r.pair_range r p
  have y : pairEnergy j r r ≤ 101 := b.2.trans (by rw [u];exact r.reciprocal.2)
  have z : pairEnergy j guardLine guardLine ≤ 2*10^70 :=
    a.2.trans (by norm_num [guardLine,eps])
  rw [Fin.prod_univ_two]
  exact (mul_le_mul z y b.1 (by norm_num)).trans (by norm_num)
end
end Explicit.Mark
