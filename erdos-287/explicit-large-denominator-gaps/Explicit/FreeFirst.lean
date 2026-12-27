import Explicit.FreeEnds
namespace Explicit.Lattice
open Mark Real Finset Filter
noncomputable section
variable {m j : ℕ}
set_option maxRecDepth 8192

theorem free_identity (p : 0 < j) (q : 0 < m) (o : Observable) :
    freeMass o j m = m*expect m (fun _ => free o j m) := by
  let n := max m (2*10^70)
  have a : 2*10^70 ≤ n := le_max_right _ _
  have b : m < n+1 := Nat.lt_succ_of_le (le_max_left _ _)
  have e : freeLayer o j m 0 = 0 := by simp [freeLayer,ordered,q.ne']
  have t : insert 1 (Icc 2 (2*10^70:ℕ)) ⊆ range (n+1) := by
    intro k h
    simp only [mem_insert,mem_Icc,mem_range] at *
    omega
  rw [expect_extend b,mul_sum]
  simp_rw [← mul_div_assoc]
  change freeMass o j m = ∑ d ∈ range (n+1), freeLayer o j m d
  rw [← sum_subset t (by
    intro d _ h
    simp only [mem_insert,mem_Icc] at h
    by_cases g : d = 0
    · exact g.symm ▸ e
    exact free_vanish q o j (by omega)),sum_insert (by simp),free_one p q]
  rfl

theorem free_first (p : 0 < j) (i : Entry) :
    ∀ᶠ m in atTop, |freeMass (.one i) j m-main i| ≤ 1/10^14 := by
  filter_upwards [raw_main p i,eventually_gt_atTop 0] with m h q
  rw [free_identity p q]
  exact (abs_sub_le _ (m*expect m (raw i j m)) _).trans
    ((add_le_add (first_loss p q i) h).trans (by norm_num))

theorem mesh_first (g : Products.Mesh) (p : 0 < j) : meshFirst g j :=
  fun i => (mesh_compare _ g p (free_first p i)).trans (by norm_num)
end
end Explicit.Lattice
