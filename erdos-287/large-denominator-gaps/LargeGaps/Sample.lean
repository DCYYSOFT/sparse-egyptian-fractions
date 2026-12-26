import LargeGaps.Rounding
namespace LargeGaps.Lines
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} {L : Lines ι} {w c : ℕ}
def sample (w c : ℕ) (a b : ℝ) (N : ℕ) :=
  (window a b N).filter (fun n => n ≡ c [MOD modulus w])

def eventSet (L : Lines ι) {S : Finset (Above w)} (f : S → Pick ι) (c : ℕ) (a b : ℝ) (N : ℕ) :=
  (sample w c a b N).filter (fun n => hits (L.eval n) S f)

theorem Screen.rounding (sc : L.Screen w c) {S : Finset (Above w)} (f : S → Pick ι)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (N : ℕ) :
    |((L.eventSet f c a b N).card:ℝ) -
      (b-a)*N/modulus w * (jointMod (underlying S) f:ℝ)⁻¹| ≤ 2 := by
  obtain ⟨x,hx⟩ := sc.full_class f
  have e : L.eventSet f c a b N =
      (window a b N).filter (fun n => n ≡ x [MOD modulus w * jointMod (underlying S) f]) := by
    ext n
    simp only [eventSet,sample,mem_filter,and_assoc,hx]
  rw [e,← div_eq_mul_inv,div_div,← Nat.cast_mul]
  exact window_count ha hab N (Nat.mul_pos (modulus_pos w) (joint_pos (underlying_prime S) f)) x

variable [Fintype ι] [DecidableEq ι]

def pairedCoeff {S : Finset (Above w)} (H : (ι → ℝ) → ℝ) (t : ℝ) (f : S → Pick ι) :=
  realCoeff H t (side (underlying S) f false) * realCoeff H t (side (underlying S) f true)

theorem sample_total {a b : ℝ} {N : ℕ} {S : Finset (Above w)}
    (h : ∀ n ∈ sample w c a b N, isolated (L.eval n) S)
    (H : (ι → ℝ) → ℝ) (t : ℝ) :
    ∑ n ∈ sample w c a b N, sieveSum (L.eval n) H t ^ 2 =
      ∑ f : S → Pick ι, (L.eventSet f c a b N).card * pairedCoeff H t f := by
  apply Eq.trans (sum_congr rfl (fun n hn => sieve_square (h n hn) H t))
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem Screen.sample_bound (sc : L.Screen w c) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {N : ℕ} {S : Finset (Above w)} (h : ∀ n ∈ sample w c a b N, isolated (L.eval n) S)
    (H : (ι → ℝ) → ℝ) (t : ℝ) :
    |(∑ n ∈ sample w c a b N, sieveSum (L.eval n) H t ^ 2) -
      (b-a)*N/modulus w * signedMean false S H t| ≤
        2 * ∑ f : S → Pick ι, |pairedCoeff H t f| := by
  rw [sample_total h,signedMean,mul_sum,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro f _
  simp only [denom,Bool.false_eq_true,ite_false,pairedCoeff]
  rw [← mul_assoc ((b-a)*N/modulus w),← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (sc.rounding f ha hab N) (abs_nonneg _)
end
end LargeGaps.Lines
