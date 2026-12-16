import Erdos287.R77

namespace Erdos287.R77
open Erdos287.R9
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

/-- Compare with the original formula using a fresh local definition of max_gap. -/
theorem frozen_statement :
    let max_gap (k : ℕ) (s : Fin k → ℕ ) : ℕ := Finset.sup Finset.univ (fun i : Fin (k - 1) =>
      s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩)
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1/ (s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ ≤ ⌊2 * (455308901 : ℝ)^127 * Real.exp 1⌋₊ →
      3 ≤ max_gap k s := finite_R77

def overlappingAfter (prev : Row) : List Row → Bool
  | [] => true
  | r :: rs =>
    decide (prev.1 < r.1 ∧ r.2 = 127 ∧ threshold r < lowerEnd prev ∧
      lowerEnd prev < lowerEnd r) && overlappingAfter r rs

/-- Each new row strictly extends and overlaps its predecessor, even if
    the predecessor is truncated to the conservative rational bound. -/
theorem boundaries :
    overlappingAfter R72.extra chain ∧
    chain.head? = some firstPair ∧ chain.getLast? = some lastPair ∧
    threshold firstPair < R72.rowLimit ∧ R72.rowLimit + 1 ≤ lowerEnd firstPair ∧
    lowerEnd lastPair < endValue := by decide +kernel

theorem size_and_gain :
    10^1100 ≤ endValue ∧ endValue < 10^1101 ∧
    6040 * 10^71 * R72.rowLimit < endValue ∧
    endValue < 6041 * 10^71 * R72.rowLimit := by decide +kernel

theorem endpoint_decimal : endValue =
    218879118145915432541883671261154420371831088274669340794394485271744905421479589919710408943562128298714326512863223260762120226531731840615458911874011306370786770611756328538869052769612206469316320800091725083118569776332344239664502149247525362634528730987368156586143530928499686199925722834300200531498692311815118617214750091856565878006111627523879661508673372991876641995257570313286474665604908711941214381364715472276994249867122806958029639791216144630069533178957326010213773344015608272230579650879242959682167434901795239514109538052820590238241647366486941834091888789454972192695662618031995040388527226515853812941888447130483185983466845561330944844378415851888029978126312072725545594691639386121880478256548944818074193140678816934097766561262086948931004270582960628077407239812272687268517663728606685796623951776045219776179610423917122292117530189198640455227557710902892048956037024613039787650844587902902029207458726207654687553434545346561459025695045055129013875203242639889455002503857330806545533692939828184145274686781356078302400942902149180290970422179271078523007 := by decide +kernel

/-- info: 'Erdos287.R77.increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms increment

/-- info: 'Erdos287.R77.finite_R77' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_R77

/-- info: 'Erdos287.R77.frozen_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frozen_statement

#print axioms frozen_statement
#print axioms boundaries
#print axioms size_and_gain
#print axioms endpoint_decimal
#print finite_R77
end Erdos287.R77
