import Explicit.NormalizeScales
namespace Explicit.Scales
noncomputable section
variable {Ω : Type*} {W : Weights Ω} {k : ℕ} (S : Scales W k)
  {X Y : Ω → ℝ} {u v : ℝ}

theorem low (h : |W.raw X / S.J - 1| ≤ 0.000000000000001) :
    |k * S.P.avg (fun n => X n/S.B) - 1| ≤ 0.00000000000001 := by
  rw [S.single]
  exact ratio_error h S.norm (by norm_num) (by norm_num)

theorem accurate (b : |u| ≤ 5) (h : |W.raw X / S.J - u| ≤ 0.0000000000001) :
    Accurate S.P k (fun n => X n/S.B) u := by
  refine ⟨b,?_⟩
  rw [S.single]
  exact ratio_error h S.norm (b.trans (by norm_num)) (by norm_num)

theorem same (b : |u| ≤ 25) (h : |W.raw (fun n => X n*Y n) / S.J - u| ≤ 0.00000018) :
    Same S.P k S.B (fun n => X n/S.B) (fun n => Y n/S.B) u 0.00000019 := by
  rw [Same,S.diagonal]
  exact ratio_error h S.norm b (by norm_num)

theorem matched (b : |u| ≤ 5) (c : |v| ≤ 5)
    (h : |W.raw (fun n => X n*Y n) / S.K - u*v| ≤ 0.0000000000001) :
    Matched S.P k (fun n => X n/S.B) (fun n => Y n/S.B) u v := by
  rw [Matched,S.double]
  have g : |u*v| ≤ 25 := by
    rw [abs_mul]
    exact (mul_le_mul b c (abs_nonneg _) (by norm_num)).trans (by norm_num)
  let x := W.raw (fun n => X n*Y n) / S.K
  have a : |x| ≤ 26 := by
    change |x-u*v| ≤ _ at h
    linarith [abs_sub_abs_le_abs_sub x (u*v)]
  have t := mul_le_mul a S.corr (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at t
  refine ratio_error (e := 0.0000000000002) ?_ S.norm g (by norm_num)
  change |x*(S.K*S.I/S.J^2)-u*v| ≤ _
  change |x-u*v| ≤ _ at h
  rw [abs_le] at h ⊢
  constructor <;> linarith
end
end Explicit.Scales
