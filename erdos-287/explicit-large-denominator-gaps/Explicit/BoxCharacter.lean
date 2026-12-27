import Explicit.BoxZeta
namespace Explicit.Distribution.Box
open Real Metric
noncomputable section
variable {B α t β : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (U : Box B α)
include U

theorem signal_le (b : (q:ℝ) ≤ exp (8*B)) (u : χ ≠ 1) (g : |t| ≤ 4*exp (4*B)) :
    α * signal (1+α) t χ ≤ 0.001 := by
  have j := (char_disc (height_center U.large g) b u).upper (U.distance t) (by simp [U.pos])
  unfold signal
  linarith only [mul_le_mul_of_nonneg_left j U.pos.le,U.budget]

theorem signal_zero (b : (q:ℝ) ≤ exp (8*B)) (u : χ ≠ 1) (g : Candidate B α β t)
    (v : χ.LFunction (atHeight β t) = 0) :
    α * signal (1+α) t χ ≤ -0.989 := by
  have j := (char_disc (height_center U.large g.single) b u).retain
    (U.candidate_dist g) v (U.distance t) (by simp [U.pos])
  unfold signal
  linarith only [mul_le_mul_of_nonneg_left j U.pos.le,U.gain g,U.budget]

theorem real_small (b : (q:ℝ) ≤ exp (8*B)) (u : χ ≠ 1) (g : Candidate B α β t)
    (v : χ.LFunction (atHeight β t) = 0) :
    χ^2 = 1 ∧ |t| < α/2 := by
  have k := U.signal_zero b u g v
  have a : 1 < 1+α := by linarith [U.pos]
  have r : χ^2 = 1 := by
    by_contra n
    linarith only [k,U.pole,mul_nonneg U.pos.le (char_triple a t χ),U.signal_le b n g.twice]
  refine ⟨r,?_⟩
  by_contra! m
  have w := U.pole_far g.twice (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
  linarith only [w,k,U.pole,mul_nonneg U.pos.le (real_triple a t r)]

theorem near_one (g : Candidate B α β t) (m : |t| < α/2) :
    ‖atHeight β t - 1‖ ≤ α := by
  refine (height_norm β t).trans ?_
  rw [abs_of_nonpos (by linarith [g.high] : β-1 ≤ 0)]
  linarith [U.pos,g.low]

theorem zero_axis (b : (q:ℝ) ≤ exp (8*B)) (u : χ ≠ 1) (g : Candidate B α β t)
    (v : χ.LFunction (atHeight β t) = 0) :
    α * signal (1+α) 0 χ ≤ -0.74 := by
  have p := U.pos
  have m := (U.real_small b u g v).2
  have y : dist (atHeight β t) (atHeight 2 0) < 5/4 := by
    have e : dist 1 (atHeight 2 0) = 1 := by simp [dist_eq_norm,atHeight];norm_num
    have a := dist_triangle (atHeight β t) 1 (atHeight 2 0)
    have d := U.near_one g m
    rw [← dist_eq_norm] at d
    linarith [U.tiny]
  have j := (char_disc (height_center U.large (t := 0) (by rw [abs_zero];positivity)) b u).retain
    y v (U.distance 0) (by simp [p])
  have k : 0.75 ≤ α * (1/(atHeight (1+α) 0 - atHeight β t)).re := by
    have d : 0 < 1+α-β := by linarith [g.high]
    have e := sq_lt_sq.mpr (by rwa [abs_of_pos (by positivity : 0 < α/2)] : |t| < |α/2|)
    rw [sub_height,phase_recip,zero_sub,neg_sq,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [sq_le_sq₀ d.le (by positivity : 0 ≤ 1.01*α) |>.mpr
      (show 1+α-β ≤ 1.01*α by linarith [g.low]),mul_le_mul_of_nonneg_left g.high p.le]
  unfold signal
  linarith only [mul_le_mul_of_nonneg_left j p.le,k,U.budget]
end
end Explicit.Distribution.Box
