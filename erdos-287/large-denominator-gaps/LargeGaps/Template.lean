import LargeGaps.Reduced
namespace LargeGaps

def slope (Q h : ℕ) (Y : ℕ → ℕ) (i : ℕ) :=
  if i < h then Q^h * (Y i+1) + Q^i - Offset h i else 0

theorem slope_digit {h Q : ℕ} (hq : h < Q) (Y : ℕ → ℕ) :
    ∀ i ≤ h, Row h (slope Q h Y) 1 i ≡ Q^i [MOD Q^h] := by
  intro i hi
  by_cases e : i = h
  · subst i
    simp [Row,Offset,slope,Nat.ModEq]
  have lt : i < h := by omega
  have q : Q ≤ Q^h := Nat.le_self_pow (by omega) _
  have a : Offset h i ≤ Q^h * (Y i+1) + Q^i := by
    have t : Q^h ≤ Q^h*(Y i+1) := Nat.le_mul_of_pos_right (Q^h) (Nat.succ_pos (Y i))
    unfold Offset
    omega
  rw [Row,slope,ite_eq_left lt,mul_one,Nat.sub_add_cancel a]
  simpa only [zero_add] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (Q^h) (Y i+1))).add_right (Q^i)

theorem slope_bounds {h Q i : ℕ} (hq : h < Q) (Y : ℕ → ℕ) (hi : 0 < i) (ih : i < h) :
    Q^h*(Y i+1) < slope Q h Y i ∧ slope Q h Y i ≤ Q^h*(Y i+2) := by
  have p : Q ≤ Q^i := Nat.le_self_pow hi.ne' _
  have z := Nat.pow_le_pow_right (by omega : 0 < Q) ih.le
  rw [slope,ite_eq_left ih,show Y i + 2 = (Y i+1)+1 by omega,mul_add (Q^h) (Y i+1),mul_one]
  unfold Offset
  omega

theorem template {Q h : ℕ} (hq : h < Q)
    (small : ∀ p : ℕ, p.Prime → p ≤ h → p ∣ Q)
    (Y : ℕ → ℕ) (order : ∀ i j, 0 < i → i < j → j < h → Y j < Y i) (z : ℕ) :
    ∃ t > z, ∃ b : ℕ → ℕ, Pattern h Q b ∧
      ∀ i, 0 < i → i < h → Q^h*t*(Y i+1) < b i ∧ b i ≤ Q^h*t*(Y i+3) := by
  obtain ⟨t,ht,dig,avoid⟩ := avoid_collisions hq small (slope_digit hq Y) z
  let b := Row h (slope Q h Y) t
  have last : b h = 0 := by simp [b,Row,Offset,slope]
  have pt : 0 < t := by omega
  have grow (i) (hi : 0 < i) (ih : i < h) : Q^h*t*(Y i+1) < b i ∧ b i ≤ Q^h*t*(Y i+3) := by
    obtain ⟨lo,up⟩ := slope_bounds hq Y hi ih
    have a := Nat.mul_lt_mul_of_pos_right lo pt
    have c := Nat.mul_le_mul_right t up
    have d : Q ≤ Q^h := Nat.le_self_pow (by omega) _
    have e := Nat.le_mul_of_pos_right (Q^h) pt
    unfold b Row Offset
    rw [mul_right_comm (Q^h) t (Y i+1),
        show Q^h*t*(Y i+3) = Q^h*(Y i+2)*t + Q^h*t by ring]
    omega
  refine ⟨t,ht,b,⟨hq,?_,last,dig,avoid⟩,grow⟩
  intro i j hi ij jh
  by_cases e : j = h
  · subst j
    rw [last]
    exact Nat.zero_lt_of_lt (grow i hi ij).1
  have lt : j < h := by omega
  have o := order i j hi ij lt
  have a := (slope_bounds hq Y hi (ij.trans lt)).1
  have c := (slope_bounds hq Y (hi.trans ij) lt).2
  have l := Nat.mul_le_mul_left (Q^h) (show Y j+2 ≤ Y i+1 by omega)
  have u := Nat.mul_lt_mul_of_pos_right (c.trans_lt (l.trans_lt a)) pt
  unfold b Row Offset
  omega
end LargeGaps
