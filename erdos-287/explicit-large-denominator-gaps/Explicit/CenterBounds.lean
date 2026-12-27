import Explicit.OffRest
namespace Explicit
noncomputable section
variable {Ω : Type*} (P : Probability Ω) (k : ℕ)
def Accurate (X : Ω → ℝ) (u : ℝ) := |u| ≤ 5 ∧ |k * P.avg X - u| ≤ 0.000000000001
def Matched (X Y : Ω → ℝ) (u v : ℝ) :=
  |(k:ℝ)^2 * P.avg (fun n => X n * Y n) - u*v| ≤ 0.000000000001
def Same (B : ℝ) (X Y : Ω → ℝ) (u e : ℝ) :=
  |k*B*P.avg (fun n => X n * Y n)-u| ≤ e

variable {P k} {X Y : Ω → ℝ} {u v : ℝ}
theorem Accurate.bound (h : Accurate P k X u) : |k * P.avg X| ≤ 6 := by
  linarith [abs_sub_abs_le_abs_sub (k * P.avg X) u,h.1,h.2]

theorem Matched.close (a : Accurate P k X u) (b : Accurate P k Y v)
    (h : Matched P k X Y u v) : |off P k X Y| ≤ 0.0000000001 := by
  have r := mul_le_mul a.bound b.2 (abs_nonneg _) (by norm_num)
  have s := mul_le_mul a.2 b.1 (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at r s
  rw [Matched,abs_le] at h
  rw [off,Probability.cov,abs_le]
  constructor <;> linarith

theorem Same.close {B e z : ℝ} (a : Accurate P k X u) (b : Accurate P k Y v)
    (hp : 0 < (k:ℝ)) (lo : 0 ≤ B) (hi : B ≤ 0.000000000001 * k) (h : Same P k B X Y z e) :
    |k*B*P.cov X Y-z| ≤ e + 0.000000000036 := by
  have r := mul_le_mul a.bound b.bound (abs_nonneg _) (by norm_num)
  have t := mul_le_mul r hi lo (by norm_num)
  rw [← abs_mul,← abs_of_nonneg lo,← abs_mul,abs_le] at t
  have q : |k*B*(P.avg X*P.avg Y)| ≤ 0.000000000036 := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith
  rw [Same,abs_le] at h
  rw [Probability.cov,abs_le]
  rw [abs_le] at q
  constructor <;> linarith
end
end Explicit
