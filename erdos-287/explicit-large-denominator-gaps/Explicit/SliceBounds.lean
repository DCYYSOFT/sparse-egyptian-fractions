import Explicit.Slice
namespace Explicit.Slice
open Real
noncomputable section
variable {H : ℕ} (s : Slice (unitLength H) (cutoff H))

theorem d_lower (l : 1940400 ≤ log H) : 0.99999*unitLength H ≤ s.D := by
  have r := cutoff_low l
  have t : 1/(1+cutoff H/2) ≤ 0.00001 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith [s.D_bounds.1,mul_le_mul_of_nonneg_left t s.lp.le]

theorem d_upper : s.D ≤ unitLength H := by
  have p := s.rp
  exact s.D_bounds.2.trans (mul_le_of_le_one_right s.lp.le
    (sub_le_self _ (by positivity)))

theorem a_upper (p : 0 < H) (l : 1940400 ≤ log H) :
    s.A ≤ unitLength H * log H := by
  have a := cutoff_high p l
  have b := cutoff_low l
  exact s.A_bounds.2.trans (mul_le_mul_of_nonneg_left
    (log_le_log (by linarith) (by linarith)) s.lp.le)

theorem a_lower (l : 1940400 ≤ log H) :
    0.99989*unitLength H*log H ≤ s.A := by
  linarith [s.A_bounds.1,mul_le_mul_of_nonneg_left (cutoff_log l) s.lp.le]

theorem small_ratio (p : 0 < H) (l : 1940400 ≤ log H) :
    s.A^2 ≤ 0.00000000000001*s.D := by
  have r := s.rp
  have a := s.lp
  have u : 0 < log H := by linarith
  have b : s.A ≤ unitLength H * cutoff H :=
    s.A_bounds.2.trans (mul_le_mul_of_nonneg_left
      (by linarith [log_le_sub_one_of_pos (show 0 < 1+cutoff H by positivity)]) a.le)
  have t : 0 ≤ s.A := le_trans (by positivity) (s.a_lower l)
  have c := mul_le_mul (s.a_upper p l) b t (by positivity)
  have g := mul_le_mul_of_nonneg_left (cutoff_high p l)
    (show 0 ≤ unitLength H * log H by positivity)
  have z := unit_id p l
  unfold delta at z
  have j : unitLength H * log H * cutoff H ≤ 1/10^84 := by linarith
  linarith [mul_le_mul_of_nonneg_left j a.le,s.d_lower l]

def profile (p : 0 < H) (l : 1940400 ≤ log H) : Profile H where
  A := s.A
  D := s.D
  pos := lt_of_lt_of_le (mul_pos (by norm_num) s.lp) (s.d_lower l)
  below := s.a_lower l
  above := s.d_upper
  support := s.small_ratio p l
end
end Explicit.Slice
