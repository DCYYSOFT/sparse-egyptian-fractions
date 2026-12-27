import Explicit.NoHit
import Explicit.Probability
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*} (P : Probability Ω)

namespace Envelope
variable (E : Envelope)

theorem charge_bound (U : Ω → Freq → ℂ) (j : Freq)
    (b : P.avg (fun i => ‖U i j‖^2) ≤ E.s j ^ 2) :
    P.avg (fun i => E.charge j (‖U i j‖^2)) ≤ E.charge j (E.s j ^ 2) := by
  obtain ⟨u,v,up,t⟩ := E.charge_affine j
  simp_rw [t,P.add,P.scale,P.const]
  exact add_le_add_left (mul_le_mul_of_nonneg_left b up) _

theorem edge_criterion (X Y : Ω → Vertex → ℝ) (U : Ω → Freq → ℂ)
    (h : ∀ i ∈ P.space, ∀ x, 0 ≤ X i x ∧ X i x ≤ Y i x)
    (center : P.avg (fun i => (U i 0).re) = 0)
    (var : ∀ j, P.avg (fun i => ‖U i j‖^2) ≤ E.s j ^ 2)
    (gain : G + P.avg (fun i => residual (X i) (Y i) (U i)) +
      ∑ j, E.charge j (E.s j ^ 2) < 2*G*P.avg (fun i => volume (X i))) :
    ∃ i ∈ P.space, ∃ x y, linked x y ∧ 0 < X i x ∧ 0 < X i y := by
  by_contra err
  let S := fun i => univ.filter (fun x => 0 < X i x)
  have a (i : Ω) (m : i ∈ P.space) : independent (S i) :=
    fun x hx y hy e => err ⟨i,m,x,y,e,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  have z (i : Ω) (m : i ∈ P.space) (x) (n : x ∉ S i) : X i x = 0 :=
    le_antisymm (le_of_not_gt (fun p => n (mem_filter.mpr ⟨mem_univ x,p⟩))) (h i m x).1
  have r := P.mono (fun i m => E.no_hit (a i m) (h i m) (z i m) (U i))
  rw [P.scale,P.add,P.add,P.add,P.const,center,add_zero,P.swap] at r
  exact gain.not_ge (r.trans (add_le_add le_rfl (sum_le_sum (fun j _ => E.charge_bound P U j (var j)))))
end Envelope
end
end Explicit
