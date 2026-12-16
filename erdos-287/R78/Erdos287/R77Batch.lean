import Erdos287.PrimeCheck

namespace Erdos287.R77
open Erdos287.R9

/-- Certify an arbitrary list of new rows, separately from the R9 table. -/
def Certified (rs : List Row) : Prop := ∀ r ∈ rs, PrimePair r

/-- A block of checked Lucas trees and top witnesses extends the certified suffix. -/
theorem add_block (rs : List Row) (n k : ℕ) (cs : List Cert)
    (tail : Certified (rs.drop (n+k)))
    (bases : checkBases ((rs.drop n).take k) cs)
    (tops : ((rs.drop n).take k).all topCheck) : Certified (rs.drop n) := by
  intro r hr
  rw [← List.take_append_drop k (rs.drop n), List.mem_append] at hr
  rcases hr with hr | hr
  · have hp := checked_bases bases r hr
    exact ⟨hp, top_prime_of_check r hp (List.all_eq_true.mp tops r hr)⟩
  · apply tail r
    simpa [List.drop_drop, Nat.add_comm] using hr

end Erdos287.R77
