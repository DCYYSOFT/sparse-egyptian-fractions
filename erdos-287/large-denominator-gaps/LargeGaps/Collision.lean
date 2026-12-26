import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Order.Chebyshev
namespace LargeGaps
open Finset AddChar ZMod
open scoped ComplexConjugate
noncomputable section
variable {α β : Type*} {q : ℕ} [NeZero q]

def pairs (s : Finset α) (a : α → ZMod q) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if a i = a j then 1 else 0

def wave (s : Finset α) (a : α → ZMod q) (t : ZMod q) : ℂ :=
  ∑ i ∈ s, stdAddChar (a i * t)

lemma expand (s : Finset α) (f : α → ℂ) :
    ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, f i * conj (f j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
  simp_rw [mul_sum]

lemma orth (s : Finset α) (a : α → ZMod q) :
    ∑ t, ‖wave s a t‖ ^ 2 = q * pairs s a := by
  have h (x y : ZMod q) :
      ∑ t, stdAddChar (x*t) * conj (stdAddChar (y*t)) =
      (q : ℂ) * (if x = y then 1 else 0) := by
    simp only [← map_neg_eq_conj, ← map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
    by_cases e : x = y
    · simp [e,ZMod.card]
    · simp only [ite_eq_right e,mul_zero]
      exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar q (sub_ne_zero.mpr e))
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, wave, expand, pairs, Complex.ofReal_mul, Complex.ofReal_natCast,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  rw [sum_comm]
  apply Eq.trans _ (mul_sum ..).symm
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,mul_sum]
  exact sum_congr rfl (fun j _ => h (a i) (a j))

lemma byFibres (s : Finset α) (a : α → ZMod q) (f : ZMod q → ℝ) :
    ∑ i ∈ s, f (a i) = ∑ t, ((s.filter (fun i => a i = t)).card : ℝ) * f t := by
  rw [← sum_fiberwise_of_maps_to (g := a) (fun _ _ => mem_univ _) (fun i => f (a i))]
  apply sum_congr rfl
  intro t _
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i h => congrArg f (mem_filter.mp h).2

lemma cs (s : Finset α) (a : α → ZMod q) (u : Finset β) (b : β → ZMod q) :
    (∑ j ∈ u, ‖wave s a (b j)‖)^2 ≤ pairs u b * (q * pairs s a) := by
  let F (t : ZMod q) : ℝ := (u.filter fun j => b j = t).card
  have e : pairs u b = ∑ t, F t ^ 2 := by
    have k := byFibres u b F
    change (∑ i ∈ u, F (b i)) = ∑ t, F t * F t at k
    simp only [← sq] at k
    rw [← k]
    apply sum_congr rfl
    intro j hj
    unfold F
    simp [eq_comm, sum_boole]
  rw [byFibres u b (fun t => ‖wave s a t‖), ← orth, e]
  exact sum_mul_sq_le_sq_mul_sq univ F _

lemma firstCS (s : Finset α) (w f : α → ℂ) (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    ‖∑ i ∈ s, w i * f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h : ‖∑ i ∈ s, w i * f i‖ ≤ ∑ i ∈ s, ‖f i‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw i hi)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans sq_sum_le_card_mul_sum_sq

theorem joint (s : Finset α) (u : Finset β) (a : α → ZMod q) (b : β → ZMod q)
    (w : α → ℂ) (v : β → ℂ) (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) (hv : ∀ j ∈ u, ‖v j‖ ≤ 1) :
    ‖∑ i ∈ s, w i * ∑ j ∈ u, v j * stdAddChar (a i * b j)‖ ^ 4 ≤
      (s.card : ℝ)^2 * (pairs (u ×ˢ u) (fun z => b z.1 - b z.2) * (q * pairs s a)) := by
  let f (i : α) := ∑ j ∈ u, v j * stdAddChar (a i * b j)
  let d (z : β × β) := b z.1 - b z.2
  let r (z : β × β) := v z.1 * conj (v z.2)
  have eq : ((∑ i ∈ s, ‖f i‖^2 : ℝ) : ℂ) =
      ∑ z ∈ u ×ˢ u, r z * wave s a (d z) := by
    rw [Complex.ofReal_sum, sum_product]
    simp only [f, expand, wave, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i _
    simp only [r,d,map_mul,← map_neg_eq_conj]
    rw [mul_sub,sub_eq_add_neg,map_add_eq_mul]
    ring
  have z : 0 ≤ ∑ i ∈ s, ‖f i‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have h : ∑ i ∈ s, ‖f i‖^2 ≤ ∑ j ∈ u ×ˢ u, ‖wave s a (d j)‖ := by
    have e := congrArg norm eq
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg z] at e
    rw [e]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j hj
    obtain ⟨l,m⟩ := mem_product.mp hj
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    simp only [r, norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv _ l)).trans (hv _ m)
  rw [show 4 = 2*2 by decide, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) (firstCS s w f hw) 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ z h 2).trans (cs s a (u ×ˢ u) d)) (sq_nonneg _)
end
end LargeGaps
