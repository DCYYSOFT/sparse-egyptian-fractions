import Explicit.JointUnmarked
namespace Explicit.Lattice.Rays
open Mark Finset Real
noncomputable section
variable {m n r : ℕ} {i k : Entry}

theorem tally_symm (u : SeqR) : symmetric (tally u) := by
  intro d x y h
  apply Real.exp_injective
  rw [tally,tally,Real.exp_sum,Real.exp_sum]
  exact h (fun i => exp (u i))

def counted (m : ℕ) (i : Entry) (f : Stat) : Stat := fun d y => tally (markWeight m i) d y*f d y
theorem symm_counted (m : ℕ) (i : Entry) {f : Stat} (h : symmetric f) :
    symmetric (counted m i f) := fun d x y t =>
  congrArg₂ (· * ·) (tally_symm _ d x y t) (h d x y t)

theorem band_small (q : Fine m) (u : 5 ≤ i.val) (v : n ∈ band m i) :
    2*n < m := by
  have p := (band_iff q.pos u).mp v
  have e := (div_lt_iff₀ (Nat.cast_pos.mpr q.pos)).mp
    (p.2.trans_lt (Mark.supported i).2.2.2)
  exact_mod_cast (show 2*(n:ℝ) < m by linarith)

theorem select_band (q : Fine m) (u : 5 ≤ i.val) (p : m ≤ 2*r)
    {f : Stat} (h : symmetric f) :
    expect r (counted m i f) = ∑ n ∈ band m i, expect (r-n) (prepend n f)/n := by
  have t : band m i ⊆ Ioc 0 r := by
    intro n l
    have a := band_small q u l
    exact mem_Ioc.mpr ⟨(band_range q.pos u l).1,by omega⟩
  unfold counted
  rw [insertion _ h,← sum_subset t (by
    intro n _ l
    rw [markWeight,ite_eq_right (mt (band_iff q.pos u).mpr l),zero_mul,zero_div])]
  exact sum_congr rfl fun n l => by rw [markWeight,ite_eq_left ((band_iff q.pos u).mp l),one_mul]

theorem disjoint_data : ∀ i k : Entry, 5 ≤ i.val → i.val < k.val → hi i ≤ lo k := by
  decide +kernel

theorem different_band (q : Fine m) (u : 5 ≤ i.val) (v : 5 ≤ k.val) (p : n ∈ band m i) :
    markWeight m k n = if i = k then 1 else 0 := by
  have h := (band_iff q.pos u).mp p
  unfold markWeight
  by_cases a : i = k
  · subst k;rw [ite_eq_left h,ite_eq_left rfl]
  rw [ite_eq_right a,ite_eq_right]
  intro t
  have b : i.val ≠ k.val := fun l => a (Fin.ext l)
  rcases lt_or_gt_of_ne b with e|e
  · have z : (hi i:ℝ) ≤ lo k := by exact_mod_cast disjoint_data i k u e
    unfold lower upper at h t
    linarith [h.2,t.1]
  · have z : (hi k:ℝ) ≤ lo i := by exact_mod_cast disjoint_data k i v e
    unfold lower upper at h t
    linarith [h.1,t.2]
end
end Explicit.Lattice.Rays
