import LargeGaps.RootCount
namespace LargeGaps.Lines
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] {w c : ℕ} {L : Lines ι} {a b : ℝ}
  {S : Finset (Above w)}

def freeFlag (L : Lines ι) (p n : ℕ) : ℝ := 1-∑ j, L.rootFlag p j n

def centered (L : Lines ι) (p : ℕ) (i : ι) (n : ℕ) :=
  L.rootFlag p i n - L.freeFlag p n / ((p:ℝ)-Fintype.card ι)

theorem center_bound (A : ι → ℝ) (B t p : ℝ) (hp : 1 ≤ p-Fintype.card ι)
    (hA : ∀ j, |A j - t| ≤ 2) (hB : |B-p*t| ≤ 2) (i : ι) :
    |A i - (B-∑ j, A j)/(p-Fintype.card ι)| ≤ 4+2*Fintype.card ι := by
  have u := (abs_sum_le_sum_abs (fun j => A j-t) univ).trans
    (sum_le_sum (s := univ) (fun j _ => hA j))
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul] at u
  have h : |(B-∑ j, A j)/(p-Fintype.card ι)-t| ≤ 2+2*Fintype.card ι := by
    have pos : 0 < p-Fintype.card ι := by linarith
    rw [div_sub' pos.ne',abs_div,abs_of_pos pos]
    apply le_trans (div_le_self (abs_nonneg _) hp)
    rw [abs_le] at u hB ⊢
    constructor <;> linarith
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ t _).trans (by linarith [hA i])

theorem center_count (sc : L.Screen w c) (hw : Fintype.card ι ≤ w)
    (ha : 0 ≤ a) (hab : a ≤ b) (N : ℕ) (f : S → Pick ι)
    (p : Above w) (co : p.val.Coprime (jointMod (underlying S) f)) (i : ι) :
    |∑ n ∈ L.eventSet f c a b N, L.centered p.val i n| ≤ 4+2*Fintype.card ι := by
  simp only [centered,freeFlag,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_comm (s := L.eventSet f c a b N) (t := univ)]
  have hp : 1 ≤ (p.val:ℝ)-Fintype.card ι := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hw.trans_lt p.property.2
  apply center_bound _ _ _ p.val hp (root_count sc ha hab N f p co) _ i
  have e := sc.rounding f ha hab N
  have pn := p.property.1.pos
  rw [← div_eq_mul_inv,div_div] at e
  push_cast
  rw [← div_div,mul_div_cancel₀ _ (by positivity)]
  exact e
end
end LargeGaps.Lines
