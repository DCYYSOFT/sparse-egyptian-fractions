import Explicit.EulerSum
namespace Explicit
open Finset
noncomputable section

theorem reciprocal_sq (n : ℕ) :
    ∑ i ∈ range n, (1/(i:ℝ))^2 ≤ 2 := by
  rcases n with _ | _ | n
  · simp
  · norm_num
  rw [sum_range_succ',sum_range_succ']
  simp only [Nat.cast_zero,div_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    add_zero,Nat.cast_add_one,zero_add,div_one,one_pow]
  have u := sum_le_sum (s := range n) (fun i _ => Local.successive
    (show 0 < (i:ℝ)+1 by positivity))
  have e := sum_range_sub' (fun i : ℕ => 1/((i:ℝ)+1)) n
  simp only [Nat.cast_zero,zero_add,div_one,Nat.cast_add_one] at e
  rw [e] at u
  linarith [show (0:ℝ) ≤ 1/((n:ℝ)+1) by positivity]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def recip (x : ι → ℕ) := ∏ i, (1/(x i:ℝ))^2

theorem recip_bound (s : Finset (ι → ℕ)) : ∑ x ∈ s, recip x ≤ 2^Fintype.card ι := by
  let n := s.sup (fun x => univ.sup x) + 1
  have h : s ⊆ Fintype.piFinset (fun _ : ι => range n) := by
    intro x m
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f := x) (mem_univ i)).trans
      (le_sup (f := fun x => univ.sup x) m)))
  refine (sum_le_sum_of_subset_of_nonneg h fun x _ _ =>
    prod_nonneg fun _ _ => sq_nonneg _).trans ?_
  unfold recip
  rw [← prod_univ_sum (fun _ : ι => range n) (fun _ i => (1/(i:ℝ))^2),prod_const,card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (reciprocal_sq _) _

theorem recip_pairs (s : Finset ((ι → ℕ) × (ι → ℕ))) :
    ∑ x ∈ s, recip x.1 * recip x.2 ≤ (2^Fintype.card ι)^2 := by
  have e : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) :=
    fun x h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
  have u (x : ι → ℕ) : 0 ≤ recip x := prod_nonneg fun _ _ => sq_nonneg _
  refine (sum_le_sum_of_subset_of_nonneg e fun x _ _ => mul_nonneg (u _) (u _)).trans ?_
  rw [sum_product,← sum_mul_sum,sq]
  exact mul_le_mul (recip_bound _) (recip_bound _) (sum_nonneg fun _ _ => u _) (by positivity)
end
end Explicit
