import Erdos287.R77Audit

namespace Erdos287.R78
open Erdos287.R9 Erdos287.R77 Finset
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

/-- An inclusive finite version of the frozen assertion. -/
def Solved (U : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    s ⟨k-1, by omega⟩ ≤ U → 3 ≤ max_gap k s

/-- The full real endpoint of any certified row. -/
noncomputable def exactEnd (r : Row) : ℕ := ⌊(threshold r : ℝ) * Real.exp 1⌋₊

def Valid (r : Row) : Prop :=
  137 < r.1 ∧ 0 < r.2 ∧ 137 < threshold r ∧ r ≠ finalRow

instance (r : Row) : Decidable (Valid r) := by unfold Valid; infer_instance

theorem lower_safe (r : Row) (h : Valid r) : lowerEnd r ≤ exactEnd r := by
  apply Nat.le_floor
  simpa only [rowEnd, ite_eq_right h.2.2.2] using rowEnd_le_exp r

theorem exclude {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ) (hs : StrictMono s)
    (h0 : 1 < s ⟨0, by omega⟩) (hu : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (r : Row) (hv : Valid r) (hp : PrimePair r)
    (lo : threshold r < s ⟨k-1, by omega⟩) (hi : s ⟨k-1, by omega⟩ ≤ exactEnd r) :
    3 ≤ max_gap k s := by
  classical
  by_contra hg
  obtain ⟨_,bounds,unit,cross⟩ := counterexample hk s hs h0 hu hg
  have hlim : (s ⟨k-1, by omega⟩ : ℝ) ≤ (threshold r : ℝ)*Real.exp 1 :=
    (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  exact R72.row_interval (q := r.1) (r := r.2) hp.1 hv.2.1 hv.1 hp.2 hv.2.2.1
    lo hlim (univ.image s) bounds unit cross

/-- A single check for all arithmetic joins in a small block. The strict
    conditions are stronger than the weak joins needed by the coverage proof. -/
def placement (prev last : Row) (rs : List Row) : Bool :=
  joins (lowerEnd prev) rs && overlappingAfter prev rs &&
  rs.all (fun r => decide (Valid r)) &&
  decide (last ∈ rs) && (lastEnd (lowerEnd prev) rs == lowerEnd last) &&
  decide (threshold last ≤ lowerEnd last)

theorem advance {prev last : Row} (rs : List Row)
    (base : Solved (exactEnd prev)) (validPrev : Valid prev)
    (cert : Certified rs) (placed : placement prev last rs) : Solved (exactEnd last) := by
  simp only [placement, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at placed
  obtain ⟨⟨⟨⟨⟨hj,_⟩,hvalid⟩,hm⟩,he⟩,hle⟩ := placed
  have ok : ∀ r ∈ rs, Valid r := fun r hr =>
    of_decide_eq_true (List.all_eq_true.mp hvalid r hr)
  intro k hk s hs h0 hu hi
  by_cases small : s ⟨k-1, by omega⟩ ≤ exactEnd prev
  · exact base k hk s hs h0 hu small
  have lo := (lower_safe prev validPrev).trans_lt (lt_of_not_ge small)
  by_cases tail : s ⟨k-1, by omega⟩ ≤ lowerEnd last
  · obtain ⟨r,hr,hl,hh⟩ := covers rs hj lo (he.symm ▸ tail)
    exact exclude hk s hs h0 hu r (ok r hr) (cert r hr) hl (hh.trans (lower_safe r (ok r hr)))
  · exact exclude hk s hs h0 hu last (ok last hm) (cert last hm)
      (hle.trans_lt (lt_of_not_ge tail)) hi

theorem initial : Solved (exactEnd lastPair) := by
  unfold exactEnd
  rw [← endValue_floor, endValue_eq]
  exact finite_R77

def lowerFloor (r : Row) (n : ℕ) : ℕ := threshold r * (partialExp n).1 / (partialExp n).2

def upperFloor (r : Row) (n : ℕ) : ℕ :=
  threshold r * (n*(partialExp n).1+1) / (n*(partialExp n).2)

private theorem floor_rat (t a b : ℕ) :
    ⌊(t : ℝ) * (a / (b : ℝ))⌋₊ = t*a/b := by
  rw [← mul_div_assoc, ← Nat.cast_mul, Nat.floor_div_eq_div]

theorem floor_eq (r : Row) (n : ℕ) (hn : 0 < n)
    (same : lowerFloor r n = upperFloor r n) : exactEnd r = lowerFloor r n := by
  obtain ⟨hl,hu⟩ := exp_bracket n hn
  apply Nat.le_antisymm
  · rw [same]
    simpa only [floor_rat, exactEnd, upperFloor] using
      Nat.floor_mono (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (threshold r)))
  · simpa only [floor_rat, exactEnd, lowerFloor] using
      Nat.floor_mono (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (threshold r)))

theorem convert_end (q r : ℕ) :
    exactEnd (q,r) = ⌊2 * (q : ℝ)^r * Real.exp 1⌋₊ := by
  unfold exactEnd threshold
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

#print axioms initial
#print axioms advance
#print axioms floor_eq
end Erdos287.R78
