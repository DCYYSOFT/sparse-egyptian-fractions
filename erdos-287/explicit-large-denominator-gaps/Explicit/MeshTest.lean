import Explicit.AltBound
namespace Explicit.Mark
open Real Finset Products
noncomputable section
variable {α : Type*} {j : ℕ} {S : Finset α} {x : α → ℝ}

open scoped Classical in
def multiplicity (i : Entry) (S : Finset α) (x : α → ℝ) : ℝ :=
  if i.val < 5 then 1 else (S.filter fun a => lower i < x a ∧ x a ≤ upper i).card

def testAt (j : ℕ) (i : Entry) (S : Finset α) (x : α → ℝ) :=
  multiplicity i S x * alt j (s i) S x * alt j (z i) S x

set_option maxRecDepth 8192 in
theorem test_actual {N F : ℕ} (a : 0 < F) (r : rough N F) (j : ℕ) (i : Entry) :
    testAt j i F.primeFactors (coord N) = U j N F i := by
  rw [testAt,alt_sieve a,alt_sieve a,U,ite_eq_left r]
  rfl

theorem mult_fixed (g : Mesh) (i : Entry) (S : Finset α) (x : α → ℝ) :
    multiplicity i S (g.snap ∘ x) = multiplicity i S x := by
  classical
  simp only [multiplicity,Function.comp_apply,g.stable]

theorem mult_size (i : Entry) (x : α → ℝ) (e : (S.card:ℝ) ≤ 2*10^70) :
    |multiplicity i S x| ≤ exp (10^72) := by
  unfold multiplicity
  split
  · rw [abs_one];exact one_le_exp (by positivity)
  · rw [abs_of_nonneg (by positivity)]
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    linarith [add_one_le_exp ((10:ℝ)^72)]

theorem alt_size (p : 0 < j) (a : ∀ i ∈ S, 0 ≤ x i)
    (e : (S.card:ℝ) ≤ 2*10^70) {u : ℝ} (h : eps < u) :
    |alt j u S x| ≤ exp (10^72) := by
  refine (alt_bound p h a).trans ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow]
  exact (mul_le_of_le_one_right (by positivity)
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)] : log 2 ≤ 1)).trans (by linarith)

theorem test_size (p : 0 < j) (a : ∀ i ∈ S, 0 ≤ x i) (e : (S.card:ℝ) ≤ 2*10^70)
    (i : Entry) : |testAt j i S x| ≤ exp (10^73) := by
  have h := supported i
  rw [testAt,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul (mult_size i x e) (alt_size p a e (h.1.trans_le h.2.1))
    (abs_nonneg _) (exp_pos _).le) (alt_size p a e h.1) (abs_nonneg _) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  norm_num

theorem pair_diff {a b c d A B : ℝ} (i : |a| ≤ A) (k : |d| ≤ A) (h : |a-c| ≤ B)
    (j : |b-d| ≤ B) : |a*b-c*d| ≤ 2*(A*B) := by
  rw [show a*b-c*d = a*(b-d)+d*(a-c) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add (mul_le_mul i j (abs_nonneg _) ((abs_nonneg _).trans i))
    (mul_le_mul k h (abs_nonneg _) ((abs_nonneg _).trans k))
end
end Explicit.Mark
