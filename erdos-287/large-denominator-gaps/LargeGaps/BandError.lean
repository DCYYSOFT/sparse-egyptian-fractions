import LargeGaps.BandSharp
namespace LargeGaps.Design
open Finset Filter Lines
open scoped Topology SchwartzMap
noncomputable section
variable {h R : ℕ} {L : Lines (Fin h)} {a b δ : ℝ} (D : Design L a b δ)

def mainFactor (N : ℕ) :=
  signedMean true (cutoff D.w (N^2)) (D.part 1) (Real.log N)⁻¹ * Real.log N ^ (h-1)
def factorLimit := D.base * oneJ δ h * (modulus D.w).totient / (b-a)
def lineScale (i : Fin h) := (L.A i:ℝ) * (modulus D.w).totient
def scaledLog (i : Fin h) (N : ℕ) :=
  D.lineScale i * (D.primeLog i N * Real.log N ^ (h-1) / N)
def bandError (i : Fin h) (ψ : 𝓢(ℝ,ℂ)) (R N : ℕ) :=
  D.lineScale i * D.smoothLineSum i ψ N R * Real.log N ^ (h-1) / (N*Real.log N) -
    D.mainFactor N * ((primeMass ψ N (R*N)).re / (N*Real.log N))

theorem factor_pos : 0 < D.factorLimit := by
  have a := D.base_pos
  have b := D.shape_ok.jpos
  have c := Nat.totient_pos.mpr (modulus_pos D.w)
  have d := sub_pos.mpr D.room
  unfold factorLimit
  positivity

theorem factor_limit : Tendsto D.mainFactor atTop (𝓝 D.factorLimit) := by
  apply ((D.main_prime_limit.mul_const ((modulus D.w).totient:ℝ)).div_const (b-a)).congr'
  filter_upwards [eventually_gt_atTop 0] with N n
  have c := Nat.totient_pos.mpr (modulus_pos D.w)
  have d := sub_pos.mpr D.room
  unfold mainFactor primeMain
  field_simp

theorem line_pos (i : Fin h) : 0 < D.lineScale i :=
  mul_pos (by exact_mod_cast L.pos i) (by exact_mod_cast Nat.totient_pos.mpr (modulus_pos D.w))

theorem band_error (i : Fin h) (ψ : 𝓢(ℝ,ℂ)) (p : 0 < R)
    (v : ∀ᶠ N : ℕ in atTop, WindowRange ψ N (R*N))
    (hw : 12 * (h-1) ≤ D.w) (hs : δ ≤ 1/1000) :
    Tendsto (D.bandError i ψ R) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  have u := D.screen.probe_error (remain i) p v i (excluded i) (by simpa using hw)
    (projected (Fin (h-1)) (Fin 1) (scaleCount h) (reach h)) (sectionLine D.step) hs
    (D.narrow_part 1) (half_pos ep)
  filter_upwards [u,eventually_gt_atTop 1] with N t n
  have l := Real.log_pos (by exact_mod_cast n : (1:ℝ) < N)
  rw [Fintype.card_fin] at t
  have z := le_trans (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _)
    (pow_nonneg l.le _)) t
  have re (a : ℝ) (b : ℂ) : ((a:ℂ)*b).re = a*b.re := by rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [Complex.sub_re,← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_mul,re,re] at z
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt _ (half_lt_self ep)
  have q := (div_le_iff₀ (by positivity : (0:ℝ) < N*Real.log N)).mpr z
  convert q using 1
  unfold bandError lineScale mainFactor smoothLineSum part
  conv_rhs => rw [← abs_of_nonneg (pow_nonneg l.le (h-1)),← abs_mul,← abs_of_pos (show (0:ℝ) < N*Real.log N by positivity),← abs_div]
  congr 1
  ring
end
end LargeGaps.Design
