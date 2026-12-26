import LargeGaps.AwayLine
import LargeGaps.Reorder
namespace LargeGaps
open Finset Lines
noncomputable section

def SmoothLine.diff (v : SmoothLine) (x : ℝ) : SmoothLine where
  f := difference x v.f
  compact := v.compact.sub (v.compact.comp_homeomorph (Homeomorph.addRight x))
  smooth := v.smooth.sub (v.smooth.comp (contDiff_id.add contDiff_const))

theorem SmoothLine.cut_diff (v : SmoothLine) {r x : ℝ} (hx : 0 ≤ x)
    (hv : ∀ t, r ≤ t → v.f t = 0) (t : ℝ) (ht : r ≤ t) : (v.diff x).f t = 0 := by
  change v.f t - v.f (t+x) = 0
  rw [hv t ht,hv (t+x) (by linarith),sub_zero]

namespace Design
variable {h N n : ℕ} {L : Lines (Fin h)} {a b δ : ℝ} (D : Design L a b δ)

theorem marked_sieve (i : Fin h) (p : Above D.w) (v : SmoothLine)
    (hn : 1 < N) (np : 0 < n) (m : p.val ∣ L.eval n i) :
    sieveSum (L.eval n) (dropPrime N p.val (D.augment (single i)
      (v.diff (Real.log p.val/Real.log N)))) (Real.log N)⁻¹ =
    sieveSum (L.eval n) (D.augment (single i) v) (Real.log N)⁻¹ := by
  let z := v.diff (Real.log p.val/Real.log N)
  have pos (j : Fin h) : 0 < L.eval n j := Nat.add_pos_left (Nat.mul_pos (L.pos j) np) _
  rw [D.aug_eq,sieve_split (single i) (L.eval n) N _ (D.part 1) (awayLine N p.val z.f)]
  · simp only [Fin.prod_univ_one,onSet,single_eq]
    rw [show sieveValue N (L.eval n i) (awayLine N p.val z.f) = _ from away_sieve hn p.property.1 m v.f]
    rfl
  intro d hd
  have dd := (mem_squareTuples pos).mp hd
  have dp (j : Fin h) := Nat.pos_of_dvd_of_pos (dd j).1 (pos j)
  have iff : p.val ∣ ∏ j, d j ↔ p.val ∣ d i := by
    constructor
    · intro e
      obtain ⟨j,_,hj⟩ := (p.property.1.prime.dvd_finsetProd_iff _).mp e
      have t := D.screen.apart p n j i (hj.trans (dd j).1) m
      exact t ▸ hj
    · exact fun e => e.trans (dvd_prod_of_mem d (mem_univ i))
  rw [drop_eval hn _ _ _ dp,augment,extra_value]
  simp only [iff,Fin.prod_univ_one,onSet,single_eq,away_eval hn _ _ (dp i)]
  split
  · simp
  · rfl
end Design
end
end LargeGaps
