import Explicit.MixWindow
import Explicit.LongPair
namespace Explicit
open Geometry Real
theorem Design.complete_pair {k H p M : ℕ} (D : Design k H p)
    (l : 1940400 ≤ log H) (m : onset H ≤ M) {a b : Label k} (h : a ≠ b) :
    D.LongPair l m h := by
  refine ⟨D.long_mean l m h,?_⟩
  intro i t
  rcases t with rfl|rfl
  · simpa only [(D.right_two h).1] using D.long_tiny l m h 0
  · simpa only [(D.right_two h).2] using D.long_tiny l m h 1

theorem explicit_gap : Goal :=
  long_pair_reduction fun m _ D _ _ h => D.complete_pair dim_log m h
end Explicit
