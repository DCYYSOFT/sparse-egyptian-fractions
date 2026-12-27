import Explicit.Root
namespace Explicit
open Complex
noncomputable section
def cx : ℕ → ℤ
  | 0 => 10000000
  | 1 => 9709418
  | 2 => 8854560
  | 3 => 7485107
  | 4 => 5680647
  | 5 => 3546049
  | 6 => 1205367
  | 7 => -1205367
  | 8 => -3546049
  | 9 => -5680647
  | 10 => -7485107
  | 11 => -8854560
  | 12 => -9709418
  | 13 => -10000000
  | 14 => -9709418
  | 15 => -8854560
  | 16 => -7485107
  | 17 => -5680647
  | 18 => -3546049
  | 19 => -1205367
  | 20 => 1205367
  | 21 => 3546049
  | 22 => 5680647
  | 23 => 7485107
  | 24 => 8854560
  | 25 => 9709418
  | _ => 0

def cy : ℕ → ℤ
  | 0 => 0
  | 1 => 2393157
  | 2 => 4647232
  | 3 => 6631227
  | 4 => 8229839
  | 5 => 9350162
  | 6 => 9927089
  | 7 => 9927089
  | 8 => 9350162
  | 9 => 8229839
  | 10 => 6631227
  | 11 => 4647232
  | 12 => 2393157
  | 13 => 0
  | 14 => -2393157
  | 15 => -4647232
  | 16 => -6631227
  | 17 => -8229839
  | 18 => -9350162
  | 19 => -9927089
  | 20 => -9927089
  | 21 => -9350162
  | 22 => -8229839
  | 23 => -6631227
  | 24 => -4647232
  | 25 => -2393157
  | _ => 0

def cap : ℕ → ℕ
  | 0 => 0
  | 1 => 88722
  | 2 => 59269
  | 3 => 22896
  | 4 => 7367
  | 5 => 22278
  | 6 => 20154
  | 7 => 6778
  | 8 => 8077
  | 9 => 15675
  | 10 => 12585
  | 11 => 1784
  | 12 => 9553
  | 13 => 14296
  | 14 => 9553
  | 15 => 1784
  | 16 => 12585
  | 17 => 15675
  | 18 => 8077
  | 19 => 6778
  | 20 => 20154
  | 21 => 22278
  | 22 => 7367
  | 23 => 22896
  | 24 => 59269
  | 25 => 88722
  | _ => 0


def approxRoot (n : ℕ) := ratPoint (cx n) (cy n)
theorem table_one : approxRoot 0 = 1 := by
  apply Complex.ext <;> norm_num [approxRoot,ratPoint,cx,cy]

set_option maxHeartbeats 1500000 in
theorem table_step (i : ℕ) (m : i < 25) :
    ‖approxRoot i‖ ≤ 1.1 ∧ ‖approxRoot i * rootApprox - approxRoot (i+1)‖ ≤ 0.0000005 := by
  have t (z : ℂ) (r : ℝ) (a : 0 ≤ r) (b : normSq z ≤ r^2) : ‖z‖ ≤ r := by
    rw [← Complex.sq_norm] at b
    nlinarith
  constructor
  · apply t _ _ (by norm_num)
    interval_cases i <;> norm_num [approxRoot,ratPoint,cx,cy,normSq_apply]
  · apply t _ _ (by norm_num)
    interval_cases i <;> norm_num [approxRoot,ratPoint,cx,cy,rootApprox,normSq_apply]

theorem cap_positive (j : ℕ) (h : 0 < j) (m : j < 26) : 1700 ≤ cap j := by
  interval_cases j <;> decide
end
end Explicit
