import Explicit.ControlCopies
namespace Explicit.Design
open Geometry LargeGaps Real Mark Finset
noncomputable section
variable {k H p q B n : ℕ} (D : Design k H p)

theorem control_fiber (B n : ℕ) (u : q = 1 ∨ q.Prime) :
    (((univ.filter (fun f : D.Assign B q => D.controlJoint f*q = n)).card):ℝ) ≤
      controlCopies H n q := by
  let S := univ.filter (fun f : D.Assign B q => D.controlJoint f*q = n)
  by_cases z : S.Nonempty
  · obtain ⟨f,m⟩ := z
    have t : D.controlJoint f*q = n := (mem_filter.mp m).2
    have y : 0 < q := u.elim (fun g => g.symm ▸ Nat.one_pos) Nat.Prime.pos
    have g : S ⊆ univ.filter (fun x : D.Assign B q => D.controlJoint x = D.controlJoint f) :=
      fun x a => mem_filter.mpr ⟨mem_univ _,Nat.eq_of_mul_eq_mul_right y
        ((mem_filter.mp a).2.trans t.symm)⟩
    have c := (card_le_card g).trans
      (fiber_count (ι := ControlIndex H) (D.controlPool B q) (D.controlJoint f))
    have e : (S.card:ℝ) ≤ ((Fintype.card (ControlIndex H):ℝ)*3+1)^(D.controlJoint f).primeFactors.card :=
      by exact_mod_cast c
    refine e.trans_eq ?_
    rw [← t,controlCopies]
    rcases u with rfl|b
    · simp
    have j : 0 < D.controlJoint f := joint_pos (underlying_prime _) f
    have a := (D.control_coprime f (Or.inr b)).disjoint_primeFactors
    have v := card_union_of_disjoint a
    rw [b.primeFactors,card_singleton] at v
    simp only [Nat.primeFactors_mul j.ne' y.ne',b.primeFactors,b.ne_one,ite_false,
      mem_union,mem_singleton,or_true,ite_true,v,Nat.add_sub_cancel]
  · have a : S = ∅ := not_nonempty_iff_eq_empty.mp z
    change (S.card:ℝ) ≤ _
    rw [a,card_empty,Nat.cast_zero]
    unfold controlCopies
    dsimp only
    split_ifs <;> positivity
end
end Explicit.Design
