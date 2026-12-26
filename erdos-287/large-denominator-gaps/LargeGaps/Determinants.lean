import LargeGaps.Primitive
namespace LargeGaps
open Finset

def Offset (h i : ℕ) := h-i
def Row (h : ℕ) (a : ℕ → ℕ) (t i : ℕ) := a i*t + Offset h i

/-- Pair (i,j) has constant difference j-i. The last index h is a
dummy label with both coefficients zero. -/
def Separated (h : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ i j k l : ℕ, i < j → j ≤ h → k < l → l ≤ h → i ≤ k →
    a i*(l-k) + a l*(j-i) = a j*(l-k) + a k*(j-i) → i = k ∧ j = l

theorem separated {Q h : ℕ} {a : ℕ → ℕ} (hq : h < Q)
    (digits : ∀ i ≤ h, Row h a 1 i ≡ Q^i [MOD Q^h]) : Separated h a := by
  intro i j k l ij jh kl lh ik eq
  let d := j-i
  let e := l-k
  have de : d < Q := by unfold d; omega
  have ee : e < Q := by unfold e; omega
  have qi : 0 < Q^i := pow_pos (by omega) _
  have base : Offset h i * e + Offset h l * d = Offset h j * e + Offset h k * d := by
    have u : Offset h i = Offset h j + d := by unfold Offset d; omega
    have v : Offset h k = Offset h l + e := by unfold Offset e; omega
    rw [u,v];ring
  have full : Row h a 1 i * e + Row h a 1 l * d =
      Row h a 1 j * e + Row h a 1 k * d := by
    change a i*e+a l*d = a j*e+a k*d at eq
    simp only [Row,mul_one]
    linarith
  have m : Q^(i+1) ∣ Q^h := pow_dvd_pow _ (by omega)
  have vi := ((digits i (by omega)).of_dvd m).mul_right e
  have zero (b : ℕ) (hb : b ≤ h) (ib : i < b) : Row h a 1 b ≡ 0 [MOD Q^(i+1)] :=
    ((digits b hb).of_dvd m).trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ ib))
  have vl := (zero l lh (by omega)).mul_right d
  have vj := (zero j jh ij).mul_right e
  have x := vi.add vl
  rw [full,zero_mul,add_zero] at x
  have same : i = k := by
    by_contra ne
    have y := x.symm.trans (vj.add ((zero k (by omega) (by omega)).mul_right d))
    simp only [zero_mul,add_zero,pow_succ] at y
    exact (Nat.ne_of_gt (show 0 < e by unfold e; omega))
      (Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mul_dvd_mul_left qi (Nat.modEq_zero_iff_dvd.mp y)) ee)
  subst k
  have y := x.symm.trans (vj.add (((digits i (by omega)).of_dvd m).mul_right d))
  rw [zero_mul,zero_add,pow_succ] at y
  have ed := (Nat.ModEq.mul_left_cancel' qi.ne' y).eq_of_lt_of_lt ee de
  exact ⟨rfl,by unfold e d at ed; omega⟩

def gap (x y : ℕ) := (x-y)+(y-x)

def det (a : ℕ → ℕ) (i j k l : ℕ) : ℕ :=
  gap (a i*(l-k) + a l*(j-i)) (a j*(l-k) + a k*(j-i))

theorem collision_dvd {a : ℕ → ℕ} {h i j k l t p : ℕ}
    (ij : i < j) (jh : j ≤ h) (kl : k < l) (lh : l ≤ h)
    (u : Row h a t i ≡ Row h a t j [MOD p])
    (v : Row h a t k ≡ Row h a t l [MOD p]) (hp : p.Prime) (pt : ¬p ∣ t) :
    p ∣ det a i j k l := by
  have base : Offset h i * (l-k) + Offset h l * (j-i) =
      Offset h j * (l-k) + Offset h k * (j-i) := by
    rw [show Offset h i = Offset h j + (j-i) by unfold Offset;omega,
      show Offset h k = Offset h l + (l-k) by unfold Offset;omega]
    ring
  have z := (u.mul_right (l-k)).add (v.symm.mul_right (j-i))
  unfold Row at z
  rw [show (a i*t+Offset h i)*(l-k)+(a l*t+Offset h l)*(j-i) =
    (a i*(l-k)+a l*(j-i))*t + (Offset h i*(l-k)+Offset h l*(j-i)) by ring,
    show (a j*t+Offset h j)*(l-k)+(a k*t+Offset h k)*(j-i) =
    (a j*(l-k)+a k*(j-i))*t + (Offset h j*(l-k)+Offset h k*(j-i)) by ring,base] at z
  have s := Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr pt)
    (Nat.ModEq.add_right_cancel' _ z)
  exact Nat.dvd_add (Nat.ModEq.dvd' s.symm) (Nat.ModEq.dvd' s)
end LargeGaps
