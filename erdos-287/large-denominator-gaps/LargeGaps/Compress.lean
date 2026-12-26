import LargeGaps.Subpower
namespace LargeGaps

theorem high_low {H W C : ℝ} (hp : 0 < H) (wp : 0 < W) (cp : 0 < C) :
    let B := W*(C/(1+H*W/8))
    (2*B)^4*H^3 ≤ (16*C)^4*W ∧ (2*B)^4*H^4 ≤ (16*C)^4 := by
  intro B
  have bp : 0 < B := by unfold B; positivity
  have ub : 2*B*H ≤ 16*C := by
    unfold B
    field_simp
    linarith
  have vb : 2*B ≤ 16*C*W := by
    unfold B
    field_simp
    nlinarith [mul_pos hp wp]
  constructor
  · calc
      _ = (2*B*H)^3 * (2*B) := by ring
      _ ≤ (16*C)^3*(16*C*W) := by gcongr
      _ = _ := by ring
  · rw [← mul_pow]
    gcongr

theorem compress {M H X Y W R C T : ℝ} (mp : 0 < M) (hp : 0 < H) (xp : 0 < X)
    (yp : 0 < Y) (wp : 0 < W) (rp : 0 < R) (cp : 0 < C) (_tp : 0 ≤ T) :
    let B := W*(C/(1+H*W/8))
    M^2 * (((2*B)^4 * ((H*X)^2 * (R*M))) *
      (((M*(H*X)+(H*X)^2)*T) * ((M*Y^2+Y^4)*T))) ≤
      (16*C)^4 * T^2 * R * M^3 * X^3 * Y^2 * (M+Y^2) * (M*W+X) := by
  intro B
  obtain ⟨u,v⟩ := high_low hp wp cp
  calc
    _ = T^2*R*M^3*X^3*Y^2*(M+Y^2) * (M*((2*B)^4*H^3)+X*((2*B)^4*H^4)) := by ring
    _ ≤ T^2*R*M^3*X^3*Y^2*(M+Y^2) * (M*((16*C)^4*W)+X*(16*C)^4) := by gcongr
    _ = _ := by ring
end LargeGaps
