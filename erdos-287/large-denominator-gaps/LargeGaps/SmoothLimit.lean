import LargeGaps.SmoothError
import LargeGaps.LocalMeans
namespace LargeGaps.Design
open Finset Filter Lines
open scoped SchwartzMap Topology
noncomputable section
variable {h m g : ℕ} {L : Lines (Fin h)} {a b δ r η : ℝ}
  (D : Design L a b δ) (e : Order h 2) (v : ShortWeight m g r)

def allowance (ψ : 𝓢(ℝ,ℂ)) (η K : ℝ) (N : ℕ) :=
  ((D.smoothMain e v ψ N).re + 2*(N:ℝ)^(1-η)+K)/D.total N

theorem smooth_limit (ψ : 𝓢(ℝ,ℂ)) (hr : r < 3/11) (he : 0 < η) (K : ℝ) :
    Tendsto (D.allowance e v ψ η K) atTop
      (𝓝 ((∫ x : ℝ, ψ x).re / (b-a) * (twoK δ h / fullI δ h * lineEnergy v.v ^ 2))) := by
  have room : δ+(↑(2:ℕ):ℝ)*r ≤ 2 := by push_cast; linarith [D.upper]
  have u := wide_cutoff (w := D.w) (by simpa using D.wide)
    (projected (Fin (h-2)) (Fin 2) (scaleCount h) (reach h))
    (extra e (sectionLine D.step) v.v) room (D.aug_narrow e v.v v.cut) false
  rw [D.aug_energy,Fintype.card_fin] at u
  let J := (∫ x : ℝ, ψ x).re
  let C := J/(b-a)*(twoK δ h * lineEnergy v.v ^ 2)
  have t := ((u.const_mul (J/modulus D.w)).add
    ((polylog_zero (by linarith : 1-η<1) h).const_mul 2)).add
      ((polylog_zero (by norm_num : (0:ℝ)<1) h).const_mul K)
  have ba := sub_pos.mpr D.room
  have eq : J/modulus D.w * (ratio D.w h (selector false) *
      (twoK δ h * lineEnergy v.v ^ 2)) + 2*0 + K*0 = D.base*C := by
    change J/modulus D.w * (ratio D.w h 0 * _) + _ + _ = _
    unfold C base
    field_simp
    ring
  unfold twoK at eq
  rw [eq] at t
  rw [show J/(b-a)*(twoK δ h / fullI δ h * lineEnergy v.v ^ 2) = C/fullI δ h by unfold C; ring]
  apply D.ratio_limit (fun N => (D.smoothMain e v ψ N).re + 2*(N:ℝ)^(1-η)+K)
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  simp only [smoothMain,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Real.rpow_zero,augment,J]
  field_simp
end
end LargeGaps.Design
