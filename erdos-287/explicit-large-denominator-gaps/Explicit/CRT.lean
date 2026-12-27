import Explicit.Hit
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
namespace Explicit.Geometry
open Finset

theorem joint_divisor {ι : Type*} {s : ι → ℕ} {z : ℕ} (T : Finset ι)
    (c : ∀ i j, i ≠ j → (s i).Coprime (s j)) (h : ∀ i ∈ T, s i ∣ z) :
    ∏ i ∈ T, s i ∣ z := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a t m ih =>
    rw [prod_insert m]
    have p : (s a).Coprime (∏ i ∈ t, s i) :=
      Nat.coprime_prod_right_iff.mpr fun b n => c a b (by rintro rfl;contradiction)
    exact p.mul_dvd_of_dvd_of_dvd (h a (mem_insert_self _ _))
      (ih fun i n => h i (mem_insert_of_mem n))

theorem negative_inverse {v d : ℕ} (hd : 0 < d) (h : v.Coprime d) :
    ∃ t, d ∣ v*t+1 := by
  let r := Nat.chineseRemainder h 0 (d-1)
  obtain ⟨t,e⟩ := Nat.modEq_zero_iff_dvd.mp r.property.1
  refine ⟨t,?_⟩
  have a := r.property.2.add_right 1
  rw [e,Nat.sub_add_cancel hd] at a
  exact (a.dvd_iff dvd_rfl).mpr dvd_rfl

namespace Placement
variable {k K : ℕ} (S : Placement k K)

theorem same_residue (e : Edge k) : S.v (left e) ≡ S.v (right e) [MOD S.D e] := by
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (S.descending e).le,← S.split_diff]
  exact dvd_mul_left _ _

theorem offset (c : ∀ e f, e ≠ f → (S.D e).Coprime (S.D f))
    (u : ∀ e, (S.v (left e)).Coprime (S.D e)) :
    ∃ r < globalProduct S.D, ∀ n, S.compatible (globalProduct S.D*n+r) := by
  choose t ht using fun e => negative_inverse (S.D_pos e) (u e)
  have nz : ∀ e ∈ univ, S.D e ≠ 0 := fun e _ => (S.D_pos e).ne'
  have pp : Set.Pairwise (univ : Finset (Edge k)) (Function.onFun Nat.Coprime S.D) :=
    fun e _ f _ => c e f
  let r := Nat.chineseRemainderOfFinset t S.D univ nz pp
  refine ⟨r.val,Nat.chineseRemainderOfFinset_lt_prod t S.D nz pp,?_⟩
  intro n a
  apply joint_divisor _ c
  intro e m
  have z : globalProduct S.D*n ≡ 0 [MOD S.D e] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_univ e)) _)
  have l : S.v a ≡ S.v (left e) [MOD S.D e] := by
    rcases (mem_filter.mp m).2 with q|q
    · rw [← q]
    · rw [← q]; exact (S.same_residue e).symm
  have g := z.add (r.property e (mem_univ _))
  rw [zero_add] at g
  exact (((l.mul g).add_right 1).dvd_iff dvd_rfl).mpr (ht e)
end Placement
end Explicit.Geometry
