import Erdos287.R78
import Erdos287.R78Precision

set_option exponentiation.threshold 8192
set_option maxRecDepth 32000
set_option maxHeartbeats 0

/- Re-elaborate the literal bounded proposition in a fresh process. -/
theorem check_statement :
  let max_gap (k : ℕ) (s : Fin k → ℕ ) : ℕ  := Finset.sup Finset.univ (fun i : Fin (k - 1) =>
        s  ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩);
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1/ (s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ ≤ ⌊2 * (5481495030379787 : ℝ)^127 * Real.exp 1⌋₊ →
      3 ≤ max_gap k s := Erdos287.R78.frozen_statement

/-- info: 'Erdos287.R9.finite_R9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos287.R9.finite_R9
#print axioms Erdos287.R9.finite_R9

/-- info: 'Erdos287.R72.finite_R72' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos287.R72.finite_R72
#print axioms Erdos287.R72.finite_R72

/-- info: 'Erdos287.R72.finite_extra_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos287.R72.finite_extra_row
#print axioms Erdos287.R72.finite_extra_row

/-- info: 'Erdos287.R77.finite_R77' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos287.R77.finite_R77
#print axioms Erdos287.R77.finite_R77

/-- info: 'Erdos287.R78.B2209.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos287.R78.B2209.finite
#print axioms Erdos287.R78.B2209.finite

/-- info: 'Erdos287.R78.increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos287.R78.increment
#print axioms Erdos287.R78.increment

/-- info: 'Erdos287.R78.endpoint_decimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos287.R78.endpoint_decimal
#print axioms Erdos287.R78.endpoint_decimal

/-- info: 'Erdos287.R78.digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos287.R78.digits
#print axioms Erdos287.R78.digits

/-- info: 'Erdos287.R78.strict_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos287.R78.strict_extension
#print axioms Erdos287.R78.strict_extension

/-- info: 'Erdos287.R78.finite_R78' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos287.R78.finite_R78
#print axioms Erdos287.R78.finite_R78

/-- info: 'Erdos287.R78.frozen_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos287.R78.frozen_statement
#print axioms Erdos287.R78.frozen_statement

/-- info: 'Erdos287.R78.linked_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos287.R78.linked_statement
#print axioms Erdos287.R78.linked_statement

/-- info: 'check_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_statement
#print axioms check_statement

#check Erdos287.R78.increment
#check Erdos287.R78.endpoint_decimal
#check Erdos287.R78.digits
#print Erdos287.R78.finite_R78
#print Erdos287.R78.frozen_statement
#print Erdos287.R78.linked_statement
