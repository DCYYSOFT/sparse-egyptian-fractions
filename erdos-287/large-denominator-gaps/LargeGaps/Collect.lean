import LargeGaps.PairSupport
import LargeGaps.WeightedBV
namespace LargeGaps
open Finset Lines
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

def multBase (ι : Type*) [Fintype ι] := Fintype.card ι * 3

omit [DecidableEq ι] in
theorem collect_moduli (S : Finset (Above w)) {B : ℝ} (hb : 0 ≤ B)
    (z : (S → Pick ι) → ℝ) (hz : ∀ f, |z f| ≤ B) (Q : ℕ)
    (hs : ∀ f, z f ≠ 0 → jointMod (underlying S) f ∈ Icc 1 Q)
    (E : ℕ → ℝ) (he : ∀ m, 0 ≤ E m) :
    (∑ f, |z f| * E (jointMod (underlying S) f)) ≤
      B * ∑ m ∈ Icc 1 Q, ((multBase ι:ℝ)+1)^m.primeFactors.card * E m := by
  classical
  let q := jointMod (ι := ι) (underlying S)
  have eq (f : S → Pick ι) : |z f| * E (jointMod (underlying S) f) =
      ∑ m ∈ Icc 1 Q, if q f = m then |z f| * E m else 0 := by
    by_cases h : z f = 0
    · simp [h]
    rw [sum_eq_single_of_mem (q f) (hs f h) (fun m _ ne => ite_eq_right (Ne.symm ne)),
      ite_eq_left rfl]
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro m _
  rw [← sum_filter,← sum_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (he m)
  apply (sum_le_sum (fun f _ => hz f)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ hb
  unfold multBase
  exact_mod_cast (fiber_count (ι := ι) S m)

theorem mass_log (Q J : ℕ) :
    ∑ m ∈ Icc 1 Q, ((J:ℝ)+1)^m.primeFactors.card ≤ Q*(1+Real.log Q)^(J+1) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (log_moment Q J) (Nat.cast_nonneg Q))
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  obtain ⟨p,u⟩ := mem_Icc.mp hm
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast u) (by positivity)

theorem paired_total (S : Finset (Above w)) {K s : ℝ} {H : (ι → ℝ) → ℝ}
    (h : ∀ r, (∀ i, 0 ≤ r i) → |H r| ≤ K) (hs : narrow H s)
    {N : ℕ} (hn : 1 < N) :
    let Q := ⌊(N:ℝ)^(2*s)⌋₊
    ∑ f : S → Pick ι, |pairedCoeff H (Real.log N)⁻¹ f| ≤
      K^2 * (Q*(1+Real.log Q)^(multBase ι+1)) := by
  intro Q
  have u := collect_moduli S (sq_nonneg K) _ (paired_bound h hn) Q (paired_size hs hn)
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at u
  exact u.trans (mul_le_mul_of_nonneg_left (mass_log Q _) (sq_nonneg K))
end
end LargeGaps
