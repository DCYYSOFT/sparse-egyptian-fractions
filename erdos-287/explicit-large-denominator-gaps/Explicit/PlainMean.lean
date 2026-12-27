import Explicit.DiscreteMean
namespace Explicit
open Geometry Mark Finset
noncomputable section
variable {Ω : Type*} {k H p N : ℕ}

theorem Weights.raw_base (W : Weights Ω) (f : Entry → Ω → ℝ) (R : ℝ) :
    W.raw (combine (lifted baseInt) f)/R =
      0.9409*(W.raw (f 0)/R)+0.0582*(W.raw (f 1)/R)+0.0009*(W.raw (f 2)/R) := by
  simp only [Weights.raw,combine_base,mul_add,sum_add_distrib,add_div,← mul_div_assoc,mul_sum]
  simp_rw [mul_left_comm (W.w _) (0.9409:ℝ),mul_left_comm (W.w _) (0.0582:ℝ),mul_left_comm (W.w _) (0.0009:ℝ)]

theorem base_main :
    0.9409*main 0 + 0.0582*main 1 + 0.0009*main 2 = yMain := by
  norm_num [main,s,first,yMain]

theorem plain_of_mean {D : Design k H p} (T : RawTests D N) (a : Label k)
    (b : ∀ i, |T.W.raw (T.U a i)/T.S.J - main i| ≤ 0.0000000000001) :
    |T.W.raw (T.Y a)/T.S.J - yMain| ≤ 0.0000000000001 := by
  rw [RawTests.Y,Weights.raw_base,← base_main]
  have u := abs_le.mp (b 0)
  have v := abs_le.mp (b 1)
  have w := abs_le.mp (b 2)
  exact abs_le.mpr (by constructor <;> linarith only [u,v,w])
end
end Explicit
