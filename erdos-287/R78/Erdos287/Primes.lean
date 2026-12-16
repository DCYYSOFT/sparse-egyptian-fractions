import Erdos287.PrimeCheck

namespace Erdos287.R9

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem prime_suffix_end : PrimeSuffix 2430 := by
  intro r hr
  rw [List.drop_eq_nil_of_le table_size.le] at hr
  contradiction

/- Each generated theorem checks one bounded batch; the suffix theorem
for the next batch is its only table induction hypothesis. -/
open Lean Elab Command in
elab "provePrimeSuffixes" : command => do
  let mut hi : Nat := 2430
  let mut tail := mkIdent `prime_suffix_end
  while hi > 0 do
    let lo := hi-12
    let n := Syntax.mkNumLit (toString lo)
    let k := Syntax.mkNumLit (toString (hi-lo))
    let name := mkIdent (.mkSimple s!"prime_suffix_{lo}")
    elabCommand (← `(theorem $name : PrimeSuffix $n := by
      exact prime_block $n $k (baseWitnesses% $n $k) $tail (by decide +kernel) (by decide +kernel)))
    if (← Lean.MonadLog.hasErrors) then throwError "prime certificate block failed at {lo}"
    if lo % 120 == 6 || lo == 0 then
      liftIO <| IO.println s!"Kernel checked prime table suffix starting at {lo}"
      liftIO <| (← IO.getStdout).flush
    tail := name
    hi := lo

provePrimeSuffixes

theorem base_prime (r : Row) (hr : r ∈ rows) : Nat.Prime r.1 :=
  (prime_suffix_0 r (by simpa using hr)).1

theorem top_prime (r : Row) (hr : r ∈ rows) : Nat.Prime (threshold r+1) :=
  (prime_suffix_0 r (by simpa using hr)).2

#print axioms base_prime
#print axioms top_prime
end Erdos287.R9
