import Explicit.AdditiveSieve
namespace Explicit.SieveBound
open Finset
noncomputable section
variable {R b q r a c : ℕ}

def farey (R : ℕ) := (Icc 1 R ×ˢ range R).filter fun x => x.2 < x.1 ∧ x.2.Coprime x.1
def ratio (x : ℕ × ℕ) : ℝ := x.2 / (x.1:ℝ)

theorem gap (i : q ∈ Icc 1 R) (j : r ∈ Icc 1 R) (d : a*r < c*q) :
    (a:ℝ)/q + mesh R b ≤ c/r := by
  obtain ⟨p,u⟩ := mem_Icc.mp i
  obtain ⟨t,v⟩ := mem_Icc.mp j
  have l : (0:ℝ) < q := by exact_mod_cast (show 0 < q from p)
  have k : (0:ℝ) < r := by exact_mod_cast (show 0 < r from t)
  have e : (q:ℝ)*r ≤ (R:ℝ)^2 := by rw [sq];exact_mod_cast Nat.mul_le_mul u v
  have w : mesh R b ≤ 1/((q:ℝ)*r) := by
    rw [mesh,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (e.trans (by simp))
  refine (add_le_add le_rfl w).trans ?_
  have f : (a:ℝ)*r+1 ≤ c*q := by exact_mod_cast (show a*r+1 ≤ c*q from d)
  field_simp
  linarith

theorem separated (p : 0 < R) (b : ℕ) : Separated (farey R) ratio (mesh R b) := by
  refine ⟨by unfold mesh;positivity,?_,?_⟩
  · rintro ⟨q,a⟩ h
    obtain ⟨t,v,_⟩ := mem_filter.mp h
    have i := (mem_product.mp t).1
    have m := gap (b := b) i i (c := q) (Nat.mul_lt_mul_of_pos_right v (mem_Icc.mp i).1)
    rw [div_self (by exact_mod_cast (show q ≠ 0 from Nat.ne_of_gt (mem_Icc.mp i).1))] at m
    exact ⟨by unfold ratio;positivity,m⟩
  · rintro ⟨q,a⟩ i ⟨r,c⟩ j ne
    obtain ⟨u,_,v⟩ := mem_filter.mp i
    obtain ⟨w,_,z⟩ := mem_filter.mp j
    have l := (mem_product.mp u).1
    have k := (mem_product.mp w).1
    change a.Coprime q at v
    change c.Coprime r at z
    rcases lt_trichotomy (a*r) (c*q) with d|d|d
    · exact Or.inl (gap l k d)
    · have e := Nat.dvd_antisymm (v.symm.dvd_of_dvd_mul_left (d.symm ▸ dvd_mul_left q c))
        (z.symm.dvd_of_dvd_mul_left (d ▸ dvd_mul_left r a))
      subst r
      exact (ne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_right (mem_Icc.mp l).1 d))).elim
    · exact Or.inr (gap k l d)
end
end Explicit.SieveBound
