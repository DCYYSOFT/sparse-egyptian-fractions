import Explicit.Select
namespace Explicit.Sieve
open Finset Explicit.Geometry
variable {k H p : ℕ}

theorem choose_all (h : 10000 ≤ H) (l : 1000 ≤ Real.log H)
    (t : p ≠ 1 → p.Prime ∧ H^2 < p) (A : Finset (Label k)) (m : A.card ≤ H) :
    ∃ v, Selection H p A v := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,?_⟩
    constructor <;> simp [clean,apart,used]
  | @insert a A u ih =>
    rw [card_insert_of_notMem u] at m
    obtain ⟨v,w⟩ := ih (by omega)
    exact extend w u h l t m

variable {v : Label k → ℕ}
theorem point_mem (a : Label k) : v a ∈ used univ v :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ a))

theorem choose_placement (h : 10000 ≤ H) (l : 1000 ≤ Real.log H)
    (t : p ≠ 1 → p.Prime ∧ H^2 < p) (m : 26*k = H) :
    ∃ S : Placement k (K H), S.Avoids (2*H) ∧ apart p (used univ S.v) := by
  obtain ⟨v,s⟩ := choose_all h l t (univ : Finset (Label k))
    (by simp [Label,Vertex,m])
  have z (a : Label k) := box_spec h _ (s.box a (mem_univ _))
  have r (a : Label k) : V H ∣ v a - residue a.1 :=
    (Nat.modEq_iff_dvd' (z a).2.1).mp (s.mod a (mem_univ _)).symm
  have inj : Function.Injective v := fun _ _ e => s.inj (mem_univ _) (mem_univ _) e
  let S : Placement k (K H) := {
    pos := by have a := K_lower h; exact_mod_cast (show (0:ℝ) < K H by linarith)
    v := v
    near_center := fun a => (z a).1
    inj := inj
    congr := fun a => (dvd_mul_right _ _).trans (r a)
    lower := fun a => (z a).2.1 }
  refine ⟨S,⟨fun q pr b a => (small_dvd pr b).trans (r a),?_,?_⟩,s.sep⟩
  · intro q pr b a c ne eq div
    have nn : v a ≠ 0 := (S.bounds a).1.ne'
    rcases s.good q pr b _ (point_mem a) _ (point_mem c) _ (point_mem a) 0
      (mem_insert_self _ _) (inj.ne ne) nn eq (Nat.modEq_zero_iff_dvd.mpr div) with u|u
    · exact (S.bounds c).1.ne' u.2
    · exact nn u.1
  · intro q pr b a c d e ne nf eq ef
    rcases s.good q pr b _ (point_mem a) _ (point_mem c) _ (point_mem d) _ (point_mem e)
      (inj.ne ne) (inj.ne nf) eq ef with u|u
    · exact Or.inl ⟨inj u.1,inj u.2⟩
    · exact Or.inr ⟨inj u.1,inj u.2⟩
end Explicit.Sieve
