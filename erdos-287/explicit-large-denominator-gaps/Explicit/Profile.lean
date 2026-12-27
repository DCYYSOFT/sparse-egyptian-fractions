import Explicit.NormalizeScales
namespace Explicit
open Real
noncomputable section
def delta : ℝ := 0.001774025
def unitLength (H : ℕ) : ℝ := 0.999*delta / (H*log H)
structure Profile (H : ℕ) where
  A : ℝ
  D : ℝ
  pos : 0 < D
  below : 0.99989*unitLength H*log H ≤ A
  above : D ≤ unitLength H
  support : A^2 ≤ 0.00000000000001*D
namespace Profile
variable {H k : ℕ} (P : Profile H)
def beta := P.A^2/P.D
include P in
theorem length_pos : 0 < unitLength H := P.pos.trans_le P.above
theorem tiny : P.beta ≤ 0.00000000000001 := (div_le_iff₀ P.pos).mpr P.support

theorem prev (l : 1940400 ≤ log H) :
    0.99989^2*unitLength H*(log H)^2 ≤ P.beta := by
  have a := P.length_pos
  have t := pow_le_pow_left₀ (by have : 0 ≤ log H := by linarith
                                 positivity) P.below 2
  rw [beta,le_div_iff₀ P.pos]
  linarith only [t,mul_le_mul_of_nonneg_left P.above
    (show 0 ≤ 0.99989^2*unitLength H*(log H)^2 by positivity)]

theorem large (m : 26*k = H) (p : 0 < k) (l : 1940400 ≤ log H) :
    132.23535 ≤ (k:ℝ)*(0.999999999999999999*P.beta) := by
  have a : 0 < (k:ℝ) := by exact_mod_cast p
  have t : 0 < log H := by linarith
  have h : (H:ℝ) = 26*k := by exact_mod_cast m.symm
  have z : (k:ℝ)*unitLength H*(log H)^2 = 0.999*delta*log H/26 := by
    unfold unitLength
    rw [show (H:ℝ)*log H = 26*k*log H by rw [h]]
    field_simp
  have u := mul_le_mul_of_nonneg_left (P.prev l) a.le
  unfold delta at z
  linarith only [l,u,z]
end Profile
end
end Explicit
