import Explicit.Collision
import Explicit.Avoid
namespace Explicit.Sieve
open Finset Explicit.Geometry
variable {k H p : ℕ}
def used (A : Finset (Label k)) (v : Label k → ℕ) := insert 0 (A.image v)
structure Selection (H p : ℕ) (A : Finset (Label k)) (v : Label k → ℕ) : Prop where
  inj : Set.InjOn v A
  box : ∀ a ∈ A, v a ∈ Ioc (low H a.1) (high H a.1)
  mod : ∀ a ∈ A, v a ≡ residue a.1 [MOD V H]
  good : clean H (used A v)
  sep : apart p (used A v)

theorem extend {A : Finset (Label k)} {v : Label k → ℕ} {a : Label k}
    (s : Selection H p A v) (m : a ∉ A) (h : 10000 ≤ H) (l : 1000 ≤ Real.log H)
    (t : p ≠ 1 → p.Prime ∧ H^2 < p) (c : A.card < H) :
    ∃ w, Selection H p (insert a A) w := by
  have b : ∀ x ∈ used A v, x ≤ 2*H^(54*H) := by
    intro x u
    rcases mem_insert.mp u with rfl|u
    · exact Nat.zero_le _
    obtain ⟨i,z,rfl⟩ := mem_image.mp u
    exact (box_spec h _ (s.box i z)).2.2
  have r : (used A v).card ≤ H :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1 |>.trans c)
  obtain ⟨n,mn,q,d,f⟩ := survivor p (residue a.1) h l r b (V_pos H)
    (fun _ => V_clean h) (length h a.1).1 (length h a.1).2
  let w := Function.update v a n
  have e : w a = n := Function.update_self _ _ _
  have old (i : Label k) (u : i ∈ A) : w i = v i :=
    Function.update_of_ne (show i ≠ a by rintro rfl;contradiction) _ _
  have eq : used (insert a A) w = insert n (used A v) := by
    unfold used
    rw [image_insert,e,image_congr old,insert_comm]
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · intro i u j z g
    rcases mem_insert.mp u with rfl|ui <;> rcases mem_insert.mp z with rfl|z
    · rfl
    · rw [e,old j z] at g
      exact (d (mem_insert_of_mem (mem_image.mpr ⟨_,z,g.symm⟩))).elim
    · rw [e,old i ui] at g
      exact (d (mem_insert_of_mem (mem_image.mpr ⟨_,ui,g⟩))).elim
    · rw [old i ui,old j z] at g
      exact s.inj ui z g
  · intro i u
    rcases mem_insert.mp u with rfl|u
    · rwa [e]
    rw [old i u];exact s.box i u
  · intro i u
    rcases mem_insert.mp u with rfl|u
    · rwa [e]
    rw [old i u];exact s.mod i u
  · rw [eq];exact clean_step s.good f
  · rw [eq]
    intro ne x u y z xy
    by_contra wne
    obtain ⟨pr,big⟩ := t ne
    have j := support_extra (show 2*H < p by nlinarith) pr big (T := used A v)
    have g := old_pair (f p j) u z wne xy
    exact wne (s.sep ne x g.1 y g.2 xy)
end Explicit.Sieve
