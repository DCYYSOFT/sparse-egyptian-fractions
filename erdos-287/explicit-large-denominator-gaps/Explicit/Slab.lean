import Explicit.ScaleIntegral
namespace Explicit.Products
open Real Distribution MeasureTheory
noncomputable section

structure Segment where
  a : ℝ
  b : ℝ
  low : 1/10^70 ≤ a
  ord : a ≤ b
  high : b ≤ 2

def Segment.window (w : Segment) (N : ℕ) : Window := ⟨(N:ℝ)^w.a,(N:ℝ)^w.b⟩
def Segment.points (w : Segment) (N : ℕ) :=
  (Finset.Ioc ⌊(N:ℝ)^w.a⌋₊ ⌊(N:ℝ)^w.b⌋₊).filter Nat.Prime
def Segment.disc (w : Segment) (N : ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ n ∈ w.points N, f (t+coord N n)/n
def Segment.cont (w : Segment) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ x in Set.Ioc w.a w.b, f (t+x)/x
def slab (N : ℕ) (l u : ℝ) (t : ℝ) :=
  (Set.Ioc l u).indicator (fun y => y) (exp (log N*t))

variable {N H M n : ℕ} {l u : ℝ} (w : Segment)

theorem Segment.pos : 0 < w.a := lt_of_lt_of_le (by norm_num) w.low

theorem Segment.valid (p : (0:ℝ) < N) (t : 0 < log N) : Products.valid N (w.window N) := by
  unfold Products.valid window
  simp only [log_rpow p]
  exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_right w.low t.le],
    mul_le_mul_of_nonneg_right w.high t.le⟩

theorem Segment.mem (p : (0:ℝ) < N) :
    n ∈ w.points N ↔ accepts (w.window N) n := by
  simp only [points,Finset.mem_filter,Finset.mem_Ioc,accepts,window,
    Nat.floor_lt (by positivity : 0 ≤ (N:ℝ)^w.a),
    Nat.le_floor_iff (by positivity : 0 ≤ (N:ℝ)^w.b)]
  tauto

theorem slab_shift (v : 0 < log N) (p : 0 < l) (q : 0 < u) (t x : ℝ) :
    slab N l u (t+x) = (Set.Ioc (log l/log N-t) (log u/log N-t)).indicator
      (fun x => exp (log N*t)*exp (log N*x)) x := by
  have e : exp (log N*(t+x)) ∈ Set.Ioc l u ↔
      x ∈ Set.Ioc (log l/log N-t) (log u/log N-t) := by
    rw [Set.mem_Ioc,Set.mem_Ioc,← log_lt_log_iff p (exp_pos _),
      ← log_le_log_iff (exp_pos _) q,log_exp,sub_lt_iff_lt_add,le_sub_iff_add_le,
      div_lt_iff₀ v,le_div_iff₀ v]
    ring_nf
  unfold slab
  simp only [Set.indicator,e]
  split <;> simp [mul_add,exp_add]
end
end Explicit.Products
