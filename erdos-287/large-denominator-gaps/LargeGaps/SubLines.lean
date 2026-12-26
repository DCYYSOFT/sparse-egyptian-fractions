import LargeGaps.SectionSum
namespace LargeGaps.Lines
open Finset
noncomputable section
variable {ι κ : Type*} {w c : ℕ} (L : Lines ι) (e : κ ↪ ι)

def restrictTo : Lines κ where
  A i := L.A (e i)
  B i := L.B (e i)
  pos i := L.pos _
  primitive i := L.primitive _
  distinct i j h := L.distinct _ _ (e.injective.ne h)
  admissible p hp := by
    obtain ⟨n,u,v⟩ := L.admissible p hp
    exact ⟨n,u,fun i => v (e i)⟩

variable {L}
theorem Screen.restrictTo (sc : L.Screen w c) : (L.restrictTo e).Screen w c :=
  ⟨fun n hn i => sc.safe n hn (e i),fun i => sc.small (e i),fun i j => sc.det (e i) (e j)⟩

theorem Screen.clean (sc : L.Screen w c) {n : ℕ} (hn : n ≡ c [MOD modulus w]) (i : ι) :
    (L.eval n i).Coprime (modulus w) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  exact (p.property.coprime_iff_not_dvd.mpr
    (sc.safe n hn i p.val p.property (Nat.le_of_lt_succ (mem_range.mp (mem_subtype.mp hp))))).symm

theorem Screen.other_unit (sc : L.Screen w c) {S : Finset (Above w)}
    (f : S → Pick κ) (i : ι) (out : ∀ j, i ≠ e j) {n : ℕ}
    (hit : hits ((L.restrictTo e).eval n) S f) :
    (L.eval n i).Coprime (jointMod (underlying S) f) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨⟨j,k⟩,hj⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hp).2
  exact ((underlying_prime S p).coprime_iff_not_dvd.mpr
    (fun d => out j (sc.apart p.val n i (e j) d (hit p j k hj)))).symm

theorem Screen.omitted_class (sc : L.Screen w c) {S : Finset (Above w)}
    (f : S → Pick κ) (i : ι) (out : ∀ j, i ≠ e j) :
    ∃ x, (L.eval x i).Coprime (modulus w * jointMod (underlying S) f) ∧
      ∀ n, (n ≡ c [MOD modulus w] ∧ hits ((L.restrictTo e).eval n) S f) ↔
        n ≡ x [MOD modulus w * jointMod (underlying S) f] := by
  obtain ⟨x,hx⟩ := (sc.restrictTo e).full_class f
  obtain ⟨a,b⟩ := (hx x).mpr (Nat.ModEq.refl _)
  exact ⟨x,(sc.clean a i).mul_right (sc.other_unit e f i out b),hx⟩
end
end LargeGaps.Lines
