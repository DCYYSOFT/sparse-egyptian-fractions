import Lean

namespace Erdos287.R9

abbrev Row := Nat × Nat

def threshold (row : Row) : Nat := 2 * row.1 ^ row.2

/-- A rational lower bound for e suffices at all 2429 internal joins. -/
def lowerEnd (row : Row) : Nat := threshold row * 271828 / 100000

def joins (prev : Nat) : List Row → Bool
  | [] => true
  | row :: rows => decide (threshold row ≤ prev) && joins (lowerEnd row) rows

def lastEnd (prev : Nat) : List Row → Nat
  | [] => prev
  | row :: rows => lastEnd (lowerEnd row) rows

theorem covers {M prev : Nat} (rows : List Row) (h : joins prev rows)
    (lo : prev < M) (hi : M ≤ lastEnd prev rows) :
    ∃ row ∈ rows, threshold row < M ∧ M ≤ lowerEnd row := by
  induction rows generalizing prev with
  | nil => simp [lastEnd] at hi; omega
  | cons row rows ih =>
    simp only [joins, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases small : M ≤ lowerEnd row
    · exact ⟨row, .head _, by omega, small⟩
    · obtain ⟨w, hw, hb⟩ := ih h.2 (by omega) hi
      exact ⟨w, .tail _ hw, hb⟩

/- Parse the checked-in decimal pairs at elaboration time. The resulting
literal list and every arithmetic test below are checked by the kernel. -/
open Lean Elab Term in
elab "certificateRows%" : term => do
  let source := include_str "../certificates/all-pairs.txt"
  let mut rows : Array Expr := #[]
  for line in source.splitOn "\n" do
    if line.isEmpty then continue
    let [q, r] := line.splitOn " " | throwError "malformed row"
    let some q := q.toNat? | throwError "malformed base"
    let some r := r.toNat? | throwError "malformed exponent"
    rows := rows.push (toExpr (q,r))
  return ← Meta.mkListLit (← Meta.inferType (toExpr ((0,0) : Nat × Nat))) rows.toList

set_option maxRecDepth 32000
set_option maxHeartbeats 0

def rows : List Row := certificateRows%

theorem table_size : rows.length = 2430 := by decide +kernel
theorem table_joins : joins 4137 rows := by decide +kernel

def finalRow : Row := (116946569, 127)

theorem table_last : lastEnd 4137 rows = lowerEnd finalRow := by decide +kernel

theorem find_row {M : Nat} (lo : 4137 < M) (hi : M ≤ lowerEnd finalRow) :
    ∃ row ∈ rows, threshold row < M ∧ M ≤ lowerEnd row :=
  covers rows table_joins lo (table_last.symm ▸ hi)

/-- The partial exponential sum at 1, represented with denominator n!. -/
def partialExp : Nat → Nat × Nat
  | 0 => (1, 1)
  | n+1 =>
    let (a,b) := partialExp n
    ((n+1)*a+1, (n+1)*b)

def endpoint : Nat :=
  threshold finalRow * (partialExp 600).1 / (partialExp 600).2

theorem endpoint_bracket :
    endpoint = threshold finalRow * (600 * (partialExp 600).1 + 1) /
      (600 * (partialExp 600).2) := by decide +kernel

theorem final_mem : finalRow ∈ rows := by decide +kernel

theorem table_rows_valid : rows.all (fun row =>
    decide (53 ≤ row.1 ∧ 1 ≤ row.2 ∧ (137 < row.1 ∨ row.1 = 53 ∨ row.1 = 131))) := by
  decide +kernel

/-- Use the high-precision endpoint for the last row only. -/
def rowEnd (r : Row) : Nat := if r = finalRow then endpoint else lowerEnd r

theorem full_cover {M : Nat} (lo : 4137 < M) (hi : M ≤ endpoint) :
    ∃ r ∈ rows, threshold r < M ∧ M ≤ rowEnd r := by
  have lastLower : lowerEnd finalRow ≤ endpoint := by decide +kernel
  by_cases low : M ≤ lowerEnd finalRow
  · obtain ⟨r, hr, ht, hu⟩ := find_row lo low
    refine ⟨r, hr, ht, ?_⟩
    by_cases e : r = finalRow
    · subst r; simpa [rowEnd] using Nat.le_trans hu lastLower
    · simpa [rowEnd, e] using hu
  · have h : threshold finalRow ≤ lowerEnd finalRow := by decide +kernel
    exact ⟨finalRow, final_mem, by omega, by simpa [rowEnd] using hi⟩

#print axioms full_cover
#print axioms endpoint_bracket
end Erdos287.R9
