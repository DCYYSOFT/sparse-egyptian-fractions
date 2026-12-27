import Explicit.Frequency
import Explicit.GapSquare
namespace Explicit
open Finset
noncomputable section
namespace Envelope
variable (E : Envelope)

def charge (j : Freq) (v : ℝ) := v/4 + E.fee j v

def residual (X Y : Vertex → ℝ) (U : Freq → ℂ) :=
  dot X Y - ∑ j, corr (hat X j) (U j)

theorem no_hit {S : Finset Vertex} (a : independent S) {X Y : Vertex → ℝ}
    (h : ∀ x, 0 ≤ X x ∧ X x ≤ Y x) (hx : ∀ x ∉ S, X x = 0) (U : Freq → ℂ) :
    2*G * volume X ≤ G + residual X Y U + (U 0).re + ∑ j, E.charge j (‖U j‖^2) := by
  have t := sum_le_sum (s := univ) (fun j _ => corr_split (hat X j) (hat (marker S) j) (U j))
  rw [sum_add_distrib,sum_add_distrib,norm_cancel hx] at t
  unfold residual charge
  rw [sum_add_distrib]
  linarith only [t,dot_mono h,E.marker_cost a U]

theorem charge_affine (j : Freq) :
    ∃ u v : ℝ, 0 ≤ u ∧ ∀ y, E.charge j y = u*y+v := by
  by_cases e : j = 0
  · exact ⟨0.325,0,by norm_num,fun y => by simp [charge,fee,e]; ring⟩
  have m := mem_erase.mpr ⟨e,mem_univ j⟩
  have c : 0 < E.c j := by linarith [E.low j m]
  have p := E.pos j
  exact ⟨1/4 + E.c j / (2*E.s j),E.slope j * E.c j^2,by positivity,
    fun y => by rw [charge,fee,ite_eq_right e]; ring⟩

theorem charge_cap (j : Freq) :
    E.charge j (E.s j ^ 2) = E.s j ^ 2 / 4 +
      (if j = 0 then 0.075*E.s j^2 else E.c j * E.s j) := by
  unfold charge fee slope
  split_ifs with m
  · rfl
  · have c : 0 < E.c j := by linarith [E.low j (mem_erase.mpr ⟨m,mem_univ _⟩)]
    have p := E.pos j
    field_simp
    <;> ring
end Envelope
end
end Explicit
