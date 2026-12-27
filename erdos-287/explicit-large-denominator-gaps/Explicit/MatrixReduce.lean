import Explicit.RatioCert
namespace Explicit.Lattice.Rays
open Mark Real Filter
noncomputable section
variable {i k : Entry} {j : ℕ}

theorem double_cert (a : 5 ≤ i.val) (b : 5 ≤ k.val) :
    |doubleValue i k-entry i k| ≤ 2/10^10 := by
  have d : (0:ℝ) < den4 i k := by exact_mod_cast den_pos i k
  have h : |(jointNum i k:ℝ)-entryInt i k*10^26*(den4 i k:ℝ)| ≤ 10^26*(den4 i k:ℝ) := by
    exact_mod_cast (joint_checks i k a b).2
  have y : approxDouble i k-entry i k =
      ((jointNum i k:ℝ)-entryInt i k*10^26*den4 i k)/(10^36*den4 i k) := by
    unfold approxDouble approxRatio diagonal jointNum entry
    rw [num_cast]
    split <;> push_cast <;> field_simp <;> ring
  refine (abs_sub_le _ _ _).trans ((add_le_add (double_error a b) le_rfl).trans ?_)
  rw [y,abs_div,abs_of_pos (by positivity : (0:ℝ) < 10^36*den4 i k)]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity))).trans ?_
  field_simp
  norm_num

def mixed_check := ∀ i k : Entry, 5 ≤ i.val → k.val < 5 →
  ∀ᶠ m in atTop, |mixedSum i k m-entry i k| ≤ 1/10^7

theorem marked_cert (h : mixed_check) (v : 0 < j) (a : 5 ≤ i.val) (k : Entry) :
    ∀ᶠ m in atTop, |mean i k j m-entry i k| ≤ 15/10^8 := by
  by_cases b : k.val < 5
  · filter_upwards [mixed_bound v a b,h i k a b] with m t u
    exact (abs_sub_le _ _ _).trans ((add_le_add t u).trans (by norm_num))
  have p := Nat.le_of_not_gt b
  filter_upwards [double_main v a p] with m t
  exact (abs_sub_le _ _ _).trans ((add_le_add t (double_cert a p)).trans (by norm_num))

theorem second_reduced (h : mixed_check) (v : 0 < j) (g : Products.Mesh) :
    meshSecond g j := by
  apply mesh_second_of_mean v
  intro i k
  by_cases a : 5 ≤ i.val
  · exact marked_cert h v a k
  by_cases b : 5 ≤ k.val
  · filter_upwards [marked_cert h v b i] with m t
    rw [mean_comm,entry,table_symm i k]
    exact t
  have u := Nat.lt_of_not_ge a
  have w := Nat.lt_of_not_ge b
  filter_upwards [fine_eventually] with m p
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (mean_unmarked v p u w) (plain_cert u w)).trans (by norm_num))
end
end Explicit.Lattice.Rays
