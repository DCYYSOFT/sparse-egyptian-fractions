import Explicit.RawTests
namespace Explicit.RawTests
open Geometry
noncomputable section
variable {k H p N M : ℕ} {D : Design k H p} (T : RawTests D N)
structure Bounds : Prop where
  main_bound : ∀ i, |T.main i| ≤ 5
  y_bound : |T.y| ≤ 5
  low : ∀ a, |T.W.raw (indicator D a)/T.S.J-1| ≤ 0.000000000000001
  mean : ∀ a i, |T.W.raw (T.U a i)/T.S.J-T.main i| ≤ 0.0000000000001
  plain : ∀ a, |T.W.raw (T.Y a)/T.S.J-T.y| ≤ 0.0000000000001
  diagonal : ∀ a i j, |T.W.raw (fun n => T.U a i n*T.U a j n)/T.S.J-entry i j| ≤ 0.00000018
  yy : ∀ a b, a ≠ b → |T.W.raw (fun n => T.Y a n*T.Y b n)/T.S.K-T.y*T.y| ≤ 0.0000000000001
  uz : ∀ a b, a ≠ b → ∀ i j, control j →
    |T.W.raw (fun n => T.U a i n*T.U b j n)/T.S.K-T.main i*T.main j| ≤ 0.0000000000001
  xz : ∀ a b, a ≠ b → ∀ j, control j →
    |T.W.raw (fun n => indicator D a n*T.U b j n)/T.S.K-T.main j| ≤ 0.0000000000001

theorem estimates (v : T.Bounds) : T.normalize.Estimates where
  low a := T.S.low (v.low a)
  mean a i := T.S.accurate (v.main_bound i) (v.mean a i)
  plain a := by rw [T.normalized_y]; exact T.S.accurate v.y_bound (v.plain a)
  diagonal a i j := T.S.same (entry_bound i j) (v.diagonal a i j)
  yy a b ne := by
    rw [T.normalized_y,T.normalized_y]
    exact T.S.matched v.y_bound v.y_bound (v.yy a b ne)
  uz a b ne i j c := T.S.matched (v.main_bound i) (v.main_bound j) (v.uz a b ne i j c)
  xz a b ne j c := T.S.matched (u := 1) (by norm_num) (v.main_bound j)
    (X := indicator D a) (Y := T.U b j) (by rw [one_mul];exact v.xz a b ne j c)

theorem adjacent (h : onset H ≤ M) (U : RawTests D (scale M)) (v : U.Bounds) :
    Adjacent (scale M) (multiplier H k) :=
  Statistics.adjacent h (U.normalize.toStatistics (U.estimates v))
end
end Explicit.RawTests
