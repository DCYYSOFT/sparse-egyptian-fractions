import Explicit.MeshTest
namespace Explicit.Mark
open Real Finset Products
noncomputable section
variable {α : Type*} {j : ℕ} {S : Finset α} {x : α → ℝ}
variable (g : Mesh) (p : 0 < j) (a : ∀ i ∈ S, 0 ≤ x i) (e : (S.card:ℝ) ≤ 2*10^70)
include p a e

theorem test_mesh (i : Entry) :
    |testAt j i S x-testAt j i S (g.snap ∘ x)| ≤ exp (-(10:ℝ)^198) := by
  have h := supported i
  have b : ∀ i ∈ S, 0 ≤ (g.snap ∘ x) i := fun i t =>
    (a i t).trans (g.near _ (a i t)).1
  have v := pair_diff (alt_size p a e (h.1.trans_le h.2.1)) (alt_size p b e h.1)
    (alt_mesh g p (ramp_support i).2 a e) (alt_mesh g p (ramp_support i).1 a e)
  rw [testAt,testAt,mult_fixed,mul_assoc,mul_assoc,← mul_sub,abs_mul]
  refine (mul_le_mul (mult_size i x e) v (abs_nonneg _) (exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right exp_one_gt_two.le
    (by positivity)) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  norm_num

theorem pair_mesh (i k : Entry) :
    |testAt j i S x*testAt j k S x-
      testAt j i S (g.snap ∘ x)*testAt j k S (g.snap ∘ x)| ≤ exp (-(10:ℝ)^197) := by
  have b : ∀ i ∈ S, 0 ≤ (g.snap ∘ x) i := fun i t =>
    (a i t).trans (g.near _ (a i t)).1
  refine (pair_diff (test_size p a e i) (test_size p b e k)
    (test_mesh g p a e i) (test_mesh g p a e k)).trans ?_
  refine (mul_le_mul_of_nonneg_right exp_one_gt_two.le (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  norm_num
end
end Explicit.Mark
