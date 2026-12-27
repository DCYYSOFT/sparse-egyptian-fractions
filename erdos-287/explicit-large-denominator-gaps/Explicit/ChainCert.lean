import Explicit.PieceProof
namespace Explicit.Lattice.Rays.Cert
open Mark Real Filter Finset Topology
noncomputable section
def join (P Q : Result) : Result := ⟨P.J+Q.J,P.E+Q.E,P.ok && Q.ok⟩

def chain (i k : Entry) (B : ℤ) : List ℤ → ℤ → Result
  | [], A => pieceResult i k A B
  | M::s, A => join (pieceResult i k A M) (chain i k B s M)

theorem chain_claim (i k : Entry) (A B : ℤ) (s : List ℤ) (p : (chain i k B s A).ok = true) :
    Claim i k A B (chain i k B s A) := by
  induction s generalizing A with
  | nil => exact piece_claim i k A B p
  | cons M s ih =>
    rw [chain] at p ⊢
    have t := (Bool.and_eq_true _ _).mp p
    obtain ⟨x,h,u⟩ := piece_claim i k A M t.1
    obtain ⟨y,g,v⟩ := ih M t.2
    refine ⟨x+y,?_,?_⟩
    · rw [mul_add]
      apply (h.add g).congr
      intro m
      unfold segment
      ring
    · simp only [join,Int.cast_add,mul_add,add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add u v)

def left (i : Entry) : ℤ := lo i*100000
def right (i : Entry) : ℤ := hi i*100000

theorem segment_full {i : Entry} (a : 5 ≤ i.val) (k : Entry) (m : ℕ) :
    segment i k (left i) (right i) m = mixedSum i k m := by
  have u : left i ≤ right i :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ((intervals i).2.2.2.2 a).2.1.le) (by decide)
  have e : (left i:ℝ)/unitScale = lower i := by
    unfold left unitScale lower;push_cast;ring
  have f : (right i:ℝ)/unitScale = upper i := by
    unfold right unitScale upper;push_cast;ring
  rw [segment,prefixAt,prefixAt,← sum_Ico_eq_sub _ (end_mono u m),mixedSum,weighted,band]
  let F (n : ℕ) := mixed i k (n/m)/(n:ℝ)
  have z := sum_Ico_add' F (endIndex (left i) m) (endIndex (right i) m) 1
  simp only [F,Nat.cast_add_one,endIndex,e,f] at z ⊢
  rw [z]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext n
  rw [mem_Ico,mem_Ioc]
  omega
end
end Explicit.Lattice.Rays.Cert
