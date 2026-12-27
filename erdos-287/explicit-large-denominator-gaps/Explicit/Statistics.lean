import Explicit.RawMoments
namespace Explicit.Tests
open Geometry
noncomputable section
variable {k H p N : ℕ} {D : Design k H p}
def toStatistics (T : Tests D N) (m : T.Estimates) : Statistics D N where
  P := T.P
  support := T.support
  B := T.B
  enough := T.enough
  X n x i := T.X (x,i) n
  U x i := T.U (x,i)
  primes n h x i := T.primes n h (x,i)
  pos n h x i := (T.shape (x,i) n h).pos T.B_pos
  low x i := by linarith [(abs_le.mp (m.low (x,i))).1]
  high x i := by
    change k*T.P.avg (T.Y (x,i)) ≤ _
    linarith [(abs_le.mp (m.plain (x,i)).2).2,T.y_upper]
  square x i a b := ((m.diagonal (x,i) a b).close (m.mean (x,i) a) (m.mean (x,i) b)
    T.k_pos T.B_pos.le T.tiny).trans (by norm_num)
  prime x i a := ((prime_same T.P T.B_pos (T.shape (x,i)) (m.low (x,i)) a).close
    (T.prime_mean m (x,i)) (m.mean (x,i) a) T.k_pos T.B_pos.le T.tiny).trans (by norm_num)
  rr j x i y l ne := by
    have t := T.residual_cross m j (x,i) (y,l) ne
    rw [off,abs_mul,abs_of_nonneg (sq_nonneg _)] at t
    exact t
  xc j x i y l ne := by
    have t := off_ctrl T.P (fun a h => (m.xz (x,i) (y,l) ne a h).close
      (T.prime_mean m (x,i)) (m.mean (y,l) a)) j
    rw [off,abs_mul,abs_of_nonneg (sq_nonneg _)] at t
    exact t.trans (by norm_num)
end
end Explicit.Tests
