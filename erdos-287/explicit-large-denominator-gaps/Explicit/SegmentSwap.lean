import Explicit.SegmentBound
namespace Explicit.Products
open Real Distribution MeasureTheory
noncomputable section
variable {N : ℕ} {f : ℝ → ℝ} (w v : Segment)

def discrete (N : ℕ) (ws : List Segment) (f : ℝ → ℝ) : ℝ → ℝ :=
  ws.foldr (fun w g => w.disc N g) f
def average (ws : List Segment) (f : ℝ → ℝ) : ℝ → ℝ :=
  ws.foldr (fun w g => w.cont g) f

theorem regular_discrete (N : ℕ) (ws : List Segment) (r : Regular f) :
    Regular (discrete N ws f) := by
  induction ws with
  | nil => exact r
  | cons a ws ih => exact a.regular_disc N ih

theorem regular_average (ws : List Segment) (r : Regular f) : Regular (average ws f) := by
  induction ws with
  | nil => exact r
  | cons a ws ih => exact a.regular_cont ih

theorem swap_finite : w.disc N (v.disc N f) = v.disc N (w.disc N f) := by
  funext t
  unfold Segment.disc
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [add_right_comm, div_right_comm]

theorem swap_integral (r : Regular f) : w.cont (v.disc N f) = v.disc N (w.cont f) := by
  funext t
  unfold Segment.cont Segment.disc
  simp_rw [Finset.sum_div]
  have e (n : ℕ) (x : ℝ) : f (t+x+coord N n)/n/x = f (t+coord N n+x)/x/n := by
    rw [add_right_comm,div_right_comm]
  simp_rw [e]
  rw [integral_finsetSum]
  · simp_rw [integral_div (↑(_ : ℕ) : ℝ)]
  · intro n _
    exact (w.integrable r (t+coord N n)).div_const _

theorem swap_discrete (ws : List Segment) :
    w.disc N (discrete N ws f) = discrete N ws (w.disc N f) := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change w.disc N (a.disc N (discrete N ws f)) = _
    rw [swap_finite,ih]
    rfl

theorem swap_average (ws : List Segment) (r : Regular f) :
    w.cont (discrete N ws f) = discrete N ws (w.cont f) := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change w.cont (a.disc N (discrete N ws f)) = _
    rw [swap_integral w a (regular_discrete N ws r),ih]
    rfl
end
end Explicit.Products
