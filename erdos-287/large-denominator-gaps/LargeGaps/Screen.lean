import LargeGaps.Geometry
import LargeGaps.TupleSquare
namespace LargeGaps
open Finset
noncomputable section
variable {ι : Type*}

structure Lines (ι : Type*) where
  A : ι → ℕ
  B : ι → ℕ
  pos : ∀ i, 0 < A i
  primitive : ∀ i, (A i).Coprime (B i)
  distinct : ∀ i j, i ≠ j → A i*B j ≠ A j*B i
  admissible : ∀ p : ℕ, p.Prime → ∃ n < p, ∀ i, ¬p ∣ A i*n+B i

def Family.lines {h : ℕ} (s : Family h) : Lines (Fin h) where
  A i := s.A (i.val+1)
  B i := s.B (i.val+1)
  pos i := s.slope _ (by omega) i.isLt
  primitive i := s.primitive _ (by omega) i.isLt
  distinct i j ne := by
    have u : i.val ≠ j.val := fun a => ne (Fin.ext a)
    rcases lt_or_gt_of_ne u with l|l
    · exact s.distinct _ _ (by omega) (by omega) j.isLt
    · exact (s.distinct _ _ (by omega) (by omega) i.isLt).symm
  admissible p hp := by
    obtain ⟨n,m,u⟩ := s.admissible p hp
    exact ⟨n,m,fun i => u _ (by omega) i.isLt⟩

namespace Lines
def eval (L : Lines ι) (n : ℕ) (i : ι) := L.A i*n+L.B i

structure Screen (L : Lines ι) (w c : ℕ) : Prop where
  safe : ∀ n, n ≡ c [MOD modulus w] → ∀ i p, p.Prime → p ≤ w → ¬p ∣ L.eval n i
  small : ∀ i, L.A i ≤ w
  det : ∀ i j, L.A i * L.B j ≤ w

variable (L : Lines ι)

theorem prescreen (w : ℕ) :
    ∃ c < modulus w, ∀ n, n ≡ c [MOD modulus w] →
      ∀ i p, p.Prime → p ≤ w → ¬p ∣ L.eval n i := by
  classical
  choose x h using fun p : Nat.Primes => L.admissible p.val p.property
  let q : Nat.Primes → ℕ := Subtype.val
  have nz : ∀ p ∈ below w, q p ≠ 0 := fun p _ => p.property.ne_zero
  have pp : Set.Pairwise (below w) (Function.onFun Nat.Coprime q) :=
    fun p _ r _ ne => (Nat.coprime_primes p.property r.property).mpr (fun e => ne (Subtype.ext e))
  let u := Nat.chineseRemainderOfFinset x q (below w) nz pp
  refine ⟨u.val,Nat.chineseRemainderOfFinset_lt_prod x q nz pp,?_⟩
  intro n hn i p hp pw hd
  let P : Nat.Primes := ⟨p,hp⟩
  have pm : P ∈ below w := mem_subtype.mpr (mem_range.mpr (Nat.lt_succ_of_le pw))
  have e : n ≡ x P [MOD p] := (hn.of_dvd (dvd_prod_of_mem q pm)).trans (u.property P pm)
  exact (h P).2 i (Nat.modEq_zero_iff_dvd.mp
    (((e.mul_left (L.A i)).add_right (L.B i)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

theorem screen_exists [Fintype ι] (d : ℕ) :
    ∃ w ≥ d, ∃ c < modulus w, Screen L w c := by
  let w := d + univ.sup L.A + univ.sup (fun i => univ.sup (fun j => L.A i*L.B j))
  obtain ⟨c,m,h⟩ := L.prescreen w
  refine ⟨w,by unfold w; omega,c,m,h,?_,?_⟩
  · intro i
    have a := le_sup (s := univ) (f := L.A) (mem_univ i)
    unfold w
    omega
  · intro i j
    have a := le_sup (s := univ) (f := fun i => univ.sup (fun j => L.A i*L.B j)) (mem_univ i)
    have b := le_sup (s := univ) (f := fun j => L.A i*L.B j) (mem_univ j)
    exact (b.trans a).trans (Nat.le_add_left ..)
end Lines
end
end LargeGaps
