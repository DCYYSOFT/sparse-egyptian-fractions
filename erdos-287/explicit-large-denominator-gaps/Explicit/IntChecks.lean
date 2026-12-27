import Explicit.IntegerKernel
import Explicit.LogCode
namespace Explicit.Lattice.Rays
open Mark
def codeL (a b : ℤ) := 10^18*codeNum (b-a) (b+a)/codeDen (b+a)
def codeAt (i : Entry) := codeL (lo i) (hi i)
def jointNum (i k : Entry) :=
  num4 i k * codeAt i * ((if i = k then 10^18 else 0)+codeAt k)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem log_checks : ∀ i : Entry, 5 ≤ i.val →
    validLog (lo i) (hi i) (codeAt i) ∧ 0 ≤ codeAt i ∧ codeAt i ≤ 10^18 := by
  decide +kernel

theorem plain_checks : ∀ i k : Entry, i.val < 5 → k.val < 5 →
    |10^10*num4 i k-entryInt i k*den4 i k| ≤ den4 i k := by
  decide +kernel

theorem joint_checks : ∀ i k : Entry, 5 ≤ i.val → 5 ≤ k.val →
    |num4 i k| ≤ 10^6*den4 i k ∧
    |jointNum i k-entryInt i k*10^26*den4 i k| ≤ 10^26*den4 i k := by
  decide +kernel

theorem table_symm : ∀ i k : Entry, entryInt i k = entryInt k i := by
  decide +kernel
end Explicit.Lattice.Rays
