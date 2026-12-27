import Explicit.RampLine
namespace Explicit.Mark.RampData
open Real Smoothing LargeGaps MeasureTheory Filter
noncomputable section
variable {H j : ℕ} (r : RampData) (h : 10000 ≤ H) (l : 1940400 ≤ log H)
def amplitude := 101*r.stretch
def shape (j : ℕ) (x : ℝ) := ramp j r.edge (r.stretch*x)
def gradient (j : ℕ) (x : ℝ) := r.stretch*slopeMass j r.edge (r.stretch*x)

theorem grad_deriv (p : 0 < j) (x : ℝ) :
    HasDerivAt (r.shape j) (-r.gradient j x) x := by
  have a := (ramp_derivative p r.valid (r.stretch*x)).comp x
    ((hasDerivAt_id' x).const_mul r.stretch)
  simp only [Function.comp_def,mul_one,mul_neg,mul_comm _ r.stretch] at a
  exact a

theorem gradient_mass (p : 0 < j) (x : ℝ) :
    (∫ y in Set.Ici x, r.gradient j y) = r.shape j x := by
  have t : Tendsto (r.shape j) atTop (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y g
    exact (ramp_empty r.valid (r.upper.trans (one_le_mul_of_one_le_of_one_le r.base g))).symm
  have q := integral_Ioi_of_hasDerivAt_of_nonpos
    (r.grad_deriv p x).continuousAt.continuousWithinAt (g' := fun y => -r.gradient j y)
    (fun y _ => r.grad_deriv p y)
    (fun y _ => neg_nonpos.mpr (mul_nonneg r.pos.le (slope_range p r.valid _).1)) t
  rw [integral_neg,zero_sub,neg_inj] at q
  rw [integral_Ici_eq_integral_Ioi,q]

theorem amp_pos : 0 < r.amplitude := mul_pos (by norm_num) r.pos
theorem amplitude_norm (j : ℕ) (x : ℝ) :
    r.normalized j x = r.gradient j x/r.amplitude := by
  unfold normalized gradient amplitude
  have := r.pos
  field_simp

theorem line_tail {x : ℝ} (u : 0 ≤ x) :
    (∫ y in Set.Ici x, weightedValue (embed (r.controlled h l).toSmoothLine) y) =
      ((r.shape (1000*H) x/r.amplitude:ℝ):ℂ) := by
  rw [← r.gradient_mass (by omega : 0 < 1000*H),← integral_div,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y v
  rw [r.controlled_value h l (u.trans v),amplitude_norm]
end
end Explicit.Mark.RampData
