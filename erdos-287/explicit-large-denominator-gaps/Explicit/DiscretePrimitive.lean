import Explicit.MixedCert
namespace Explicit.Lattice.Rays.Cert
open Real Finset Filter Topology
noncomputable section
def antideriv (P : Poly) (t h x : ℝ) :=
  P.a*t+P.b*x+P.c*x*(x+h)/2+P.d*x*(x+h)*(2*x+h)/6

def partialAt (P : Poly) (m n : ℕ) :=
  antideriv P ((harmonic n:ℝ)-log m) (unitScale/m) (unitScale/m*n)

theorem poly_step (P : Poly) (t h y : ℝ) (u : y ≠ 0) :
    antideriv P (t+1/y) h (h*y)-antideriv P t h (h*(y-1)) = P.val (h*y)/y := by
  unfold antideriv Poly.val
  field_simp
  ring

theorem step_poly (P : Poly) (m n : ℕ) :
    partialAt P m (n+1)-partialAt P m n =
      P.val (unitScale/m*((n:ℝ)+1))/((n:ℝ)+1) := by
  have u : (n:ℝ)+1 ≠ 0 := by positivity
  unfold partialAt
  rw [harmonic_succ]
  push_cast
  simpa only [one_div,add_sub_cancel_right,sub_add_eq_add_sub] using
    poly_step P ((harmonic n:ℝ)-log m) (unitScale/m) ((n:ℝ)+1) u

def endIndex (A : ℤ) (m : ℕ) := ⌊((A:ℝ)/unitScale)*m⌋₊
def primitiveAt (P : Poly) (A : ℤ) :=
  antideriv P (eulerMascheroniConstant+log ((A:ℝ)/unitScale)) 0 A

theorem end_limit {A : ℤ} (h : 0 < A) :
    Tendsto (fun m : ℕ => unitScale/m*endIndex A m) atTop (𝓝 (A:ℝ)) := by
  have a : (0:ℝ) < unitScale := by unfold unitScale;norm_num
  have b : 0 < (A:ℝ)/unitScale := by positivity
  have t := Tendsto.const_mul_atTop b tendsto_natCast_atTop_atTop
  have y := (tendsto_nat_floor_div_atTop.comp t).const_mul (A:ℝ)
  rw [mul_one] at y
  apply y.congr'
  filter_upwards [eventually_gt_atTop 0] with m p
  simp only [Function.comp_apply,endIndex]
  field_simp

theorem anti_limit (P : Poly) {x y z : ℕ → ℝ} {i j k : ℝ}
    (u : Tendsto x atTop (𝓝 i)) (v : Tendsto y atTop (𝓝 j)) (w : Tendsto z atTop (𝓝 k)) :
    Tendsto (fun m => antideriv P (x m) (y m) (z m)) atTop (𝓝 (antideriv P i j k)) := by
  unfold antideriv
  exact (((u.const_mul _).add (w.const_mul _)).add
    (((w.const_mul _).mul (w.add v)).div_const _)).add
    ((((w.const_mul _).mul (w.add v)).mul ((w.const_mul _).add v)).div_const _)

theorem primitive_limit (P : Poly) {A : ℤ} (h : 0 < A) :
    Tendsto (fun m => partialAt P m (endIndex A m)) atTop (𝓝 (primitiveAt P A)) := by
  have a : (0:ℝ) < unitScale := by unfold unitScale;norm_num
  have b : 0 < (A:ℝ)/unitScale := by positivity
  have v : Tendsto (fun m : ℕ => unitScale/m) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_one,mul_zero] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul unitScale
  unfold partialAt primitiveAt endIndex
  exact anti_limit P (centered_limit b) v (end_limit h)
end
end Explicit.Lattice.Rays.Cert
