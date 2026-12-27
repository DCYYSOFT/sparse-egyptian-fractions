import Explicit.QuadReal
namespace Explicit
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem matrix_range : ∀ i j : Entry, |entryInt i j| ≤ 40000000000 := by decide +kernel

theorem entry_bound (i j : Entry) : |entry i j| ≤ 25 := by
  have a : |(entryInt i j:ℝ)| ≤ 40000000000 := by exact_mod_cast matrix_range i j
  rw [entry,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10000000000)]
  linarith
end Explicit
