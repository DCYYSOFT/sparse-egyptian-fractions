import LargeGaps.TestSquare
namespace LargeGaps.Lines
open Finset
noncomputable section
variable {ι : Type*} {w c N : ℕ} {L : Lines ι} {a b : ℝ}
  {S : Finset (Above w)} (sc : L.Screen w c)

def rootFlag (L : Lines ι) (p : ℕ) (i : ι) (n : ℕ) : ℝ :=
  if p ∣ L.eval n i then 1 else 0

include sc in
theorem root_count (ha : 0 ≤ a) (hab : a ≤ b) (N : ℕ) (f : S → Pick ι)
    (p : Above w) (co : p.val.Coprime (jointMod (underlying S) f)) (i : ι) :
    |(∑ n ∈ L.eventSet f c a b N, L.rootFlag p.val i n) -
      (b-a)*N/(modulus w * jointMod (underlying S) f * p.val : ℕ)| ≤ 2 := by
  classical
  obtain ⟨x,hx⟩ := sc.full_class f
  obtain ⟨y,hy⟩ := sc.root_at p i
  have d := (away_modulus p).mul_left co.symm
  let z := Nat.chineseRemainder d x y
  have eq : (L.eventSet f c a b N).filter (fun n => p.val ∣ L.eval n i) =
      (window a b N).filter (fun n => n ≡ z.val [MOD modulus w*jointMod (underlying S) f*p.val]) := by
    ext n
    simp only [eventSet,sample,mem_filter,hy,← Nat.modEq_and_modEq_iff_modEq_mul d]
    simp only [and_assoc]
    rw [← and_assoc (a := n ≡ c [MOD modulus w]),hx]
    exact and_congr Iff.rfl (and_congr
      ⟨fun h => h.trans z.property.1.symm,fun h => h.trans z.property.1⟩
      ⟨fun h => h.trans z.property.2.symm,fun h => h.trans z.property.2⟩)
  simp only [rootFlag,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]
  exact window_count ha hab N (Nat.mul_pos (Nat.mul_pos (modulus_pos w)
    (joint_pos (underlying_prime S) f)) p.property.1.pos) z.val
end
end LargeGaps.Lines
