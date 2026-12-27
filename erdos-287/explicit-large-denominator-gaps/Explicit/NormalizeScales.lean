import Explicit.Normalization
namespace Explicit
noncomputable section
structure Scales {Ω : Type*} (W : Weights Ω) (k : ℕ) where
  pos : 0 < (k:ℝ)
  I : ℝ
  J : ℝ
  K : ℝ
  ip : 0 < I
  jp : 0 < J
  kp : 0 < K
  corr : |K*I/J^2 - 1| ≤ 0.000000000000000003
  norm : |W.mass/I - 1| ≤ 0.000000000000000001
  size : 132.23535 ≤ k * (J/I)
  small : J/I ≤ 0.000000000001

namespace Scales
variable {Ω : Type*} {W : Weights Ω} {k : ℕ} (S : Scales W k)
def B := k * (S.J/S.I)
theorem bp : 0 < S.B := mul_pos S.pos (div_pos S.jp S.ip)
include S in
theorem mass_pos : 0 < W.mass := by
  have p : 0 < W.mass/S.I := by linarith [(abs_le.mp S.norm).1]
  simpa using (lt_div_iff₀ S.ip).mp p
def P := W.prob S.mass_pos

theorem single (X : Ω → ℝ) : k * S.P.avg (fun n => X n/S.B) = (W.raw X/S.J)/(W.mass/S.I) := by
  rw [P,W.scaled,B]
  have := S.pos
  have := S.jp
  have := S.ip
  have := S.mass_pos
  field_simp

theorem diagonal (X Y : Ω → ℝ) :
    k*S.B*S.P.avg (fun n => X n/S.B*(Y n/S.B)) =
      (W.raw (fun n => X n * Y n)/S.J)/(W.mass/S.I) := by
  rw [P,W.scaled_pair,B]
  have := S.pos
  have := S.jp
  have := S.ip
  have := S.mass_pos
  field_simp

theorem double (X Y : Ω → ℝ) :
    (k:ℝ)^2*S.P.avg (fun n => X n/S.B*(Y n/S.B)) =
      (W.raw (fun n => X n * Y n)/S.K * (S.K*S.I/S.J^2))/(W.mass/S.I) := by
  rw [P,W.scaled_pair,B]
  have := S.pos
  have := S.jp
  have := S.ip
  have := S.kp
  have := S.mass_pos
  field_simp
end Scales
end
end Explicit
