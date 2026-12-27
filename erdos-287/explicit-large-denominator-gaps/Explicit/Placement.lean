import Explicit.Products
namespace Explicit.Geometry
open Finset
variable {k K : ℕ}
def diff (e : Edge k) := residue (right e).1 - residue (left e).1
theorem diff_facts (e : Edge k) :
    0 < diff e ∧ diff e ≤ 12 ∧ diff e ∣ residue (left e).1 ∧ diff e ∣ residue (right e).1 := by
  obtain ⟨_,_,h,a,b⟩ := edge_facts (left e).1 (right e).1 e.property.1 e.property.2
  exact ⟨Nat.sub_pos_of_lt h,(Nat.sub_le _ _).trans (residue_range _).2,a,b⟩

structure Placement (k K : ℕ) where
  pos : 0 < K
  v : Label k → ℕ
  near_center : ∀ a, near a.1 ((v a:ℝ)/K)
  inj : Function.Injective v
  congr : ∀ a, Nat.factorial 12 ∣ v a - residue a.1
  lower : ∀ a, residue a.1 ≤ v a

namespace Placement
variable (S : Placement k K)
def D (e : Edge k) := (S.v (left e) - S.v (right e)) / diff e

theorem bounds (a : Label k) : 0 < S.v a ∧ S.v a ≤ 2*K := by
  have p := S.pos
  have r := (div_le_iff₀ (by positivity : (0:ℝ)<K)).mp (near_bounds (S.near_center a)).2
  exact ⟨(residue_range _).1.trans (S.lower a),by exact_mod_cast r⟩

theorem descending (e : Edge k) : S.v (right e) < S.v (left e) :=
  (gap_bounds S.pos e.property.1 e.property.2
    (S.near_center (left e)) (S.near_center (right e))).2.1

theorem diff_dvd {a : Label k} {e : Edge k} (h : diff e ∣ residue a.1) : diff e ∣ S.v a := by
  have t := (Nat.dvd_factorial (diff_facts e).1 (diff_facts e).2.1).trans (S.congr a)
  simpa only [Nat.sub_add_cancel (S.lower a)] using dvd_add t h

theorem left_dvd (e : Edge k) : diff e ∣ S.v (left e) := S.diff_dvd (diff_facts e).2.2.1
theorem right_dvd (e : Edge k) : diff e ∣ S.v (right e) := S.diff_dvd (diff_facts e).2.2.2

theorem split_diff (e : Edge k) : diff e * S.D e = S.v (left e) - S.v (right e) :=
  Nat.mul_div_cancel' (Nat.dvd_sub (S.left_dvd e) (S.right_dvd e))

theorem D_pos (e : Edge k) : 0 < S.D e := by
  have a := Nat.sub_pos_of_lt (S.descending e)
  rw [← S.split_diff] at a
  exact Nat.pos_of_mul_pos_left a

theorem D_bound (e : Edge k) : S.D e ≤ 2*K :=
  (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (S.bounds _).2)
end Placement
end Explicit.Geometry
