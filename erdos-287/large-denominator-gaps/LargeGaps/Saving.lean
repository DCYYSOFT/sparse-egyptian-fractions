import LargeGaps.Subpower
namespace LargeGaps

theorem save_room {r δ : ℝ} (e : (1+11*r)/4+2*δ < 1) (f : 7*r/2+5*δ/2 < 1) :
    ∃ η : ℝ, 0 < η ∧ 11*r + 1 + 8*δ + 16*η ≤ 4 ∧ 14*r + 10*δ + 16*η ≤ 4 := by
  refine ⟨min ((3-11*r-8*δ)/16) ((4-14*r-10*δ)/16),lt_min (by linarith) (by linarith),?_,?_⟩
  · linarith [min_le_left ((3-11*r-8*δ)/16) ((4-14*r-10*δ)/16)]
  · linarith [min_le_right ((3-11*r-8*δ)/16) ((4-14*r-10*δ)/16)]

theorem save_fourth {r δ η N C : ℝ} (n : 1 ≤ N) (hc : 0 < C) (c : 2*C ≤ N^η)
    (a : 11*r+1+8*δ+16*η ≤ 4) (b : 14*r+10*δ+16*η ≤ 4) :
    C*(N^η)^2*((N^r)^11*N^(1+η)+N^(2*δ+η)*(N^r)^14) ≤
    (N^(1-2*δ-3*η))^4 := by
  have p : 0 < N := by linarith
  let T := N^((1-2*δ-3*η)*4-3*η)
  have u : (N^r)^11*N^(1+η) ≤ T := by
    rw [← Real.rpow_mul_natCast p.le,← Real.rpow_add p]
    apply Real.rpow_le_rpow_of_exponent_le n
    push_cast
    linarith
  have v : N^(2*δ+η)*(N^r)^14 ≤ T := by
    rw [← Real.rpow_mul_natCast p.le,← Real.rpow_add p]
    apply Real.rpow_le_rpow_of_exponent_le n
    push_cast
    linarith
  calc
    _ ≤ C*(N^η)^2*(T+T) := by gcongr
    _ = 2*C*(N^η)^2*T := by ring
    _ ≤ N^η*(N^η)^2*T := by unfold T; gcongr
    _ = _ := by
      unfold T
      rw [← Real.rpow_mul_natCast p.le,← Real.rpow_mul_natCast p.le,
        ← Real.rpow_add p,← Real.rpow_add p]
      push_cast
      ring_nf
end LargeGaps
