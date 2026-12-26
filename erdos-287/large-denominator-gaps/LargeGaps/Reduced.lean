import LargeGaps.Avoidance
namespace LargeGaps
variable {h Q : ℕ} {b : ℕ → ℕ}

structure Pattern (h Q : ℕ) (b : ℕ → ℕ) : Prop where
  large : h < Q
  descending : ∀ i j : ℕ, 0 < i → i < j → j ≤ h → b j < b i
  last : b h = 0
  digits : ∀ i ≤ h, b i ≡ Q^i [MOD Q^h]
  avoid : NoDouble h Q b

def reduced (Q : ℕ) (b : ℕ → ℕ) (i j : ℕ) := (b i-b j)/Q^i

namespace Pattern
variable (p : Pattern h Q b)
include p

theorem power_dvd {i j : ℕ} (ij : i ≤ j) (jh : j ≤ h) : Q^i ∣ b j := by
  exact ((p.digits j jh).dvd_iff (pow_dvd_pow _ (ij.trans jh))).mpr (pow_dvd_pow _ ij)

theorem decompose {i j : ℕ} (ip : 0 < i) (ij : i < j) (jh : j ≤ h) :
    b i = b j + Q^i * reduced Q b i j := by
  have d : Q^i ∣ b i-b j := Nat.dvd_sub (p.power_dvd le_rfl (ij.le.trans jh))
    (p.power_dvd ij.le jh)
  unfold reduced
  rw [Nat.mul_div_cancel' d, Nat.add_sub_of_le (p.descending i j ip ij jh).le]

theorem reduced_pos {i j : ℕ} (ip : 0 < i) (ij : i < j) (jh : j ≤ h) :
    0 < reduced Q b i j := by
  have e := p.decompose ip ij jh
  have a := p.descending i j ip ij jh
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,mul_zero] at e
  omega

theorem residue {i j : ℕ} (ip : 0 < i) (ij : i < j) (jh : j ≤ h) :
    reduced Q b i j ≡ 1 [MOD Q] := by
  have u := (p.digits i (ij.le.trans jh)).of_dvd (pow_dvd_pow Q (show i+1 ≤ h by omega))
  have v : b j ≡ 0 [MOD Q^(i+1)] := Nat.modEq_zero_iff_dvd.mpr (p.power_dvd ij jh)
  have z : b j + Q^i * reduced Q b i j ≡ b j + Q^i * 1 [MOD Q^(i+1)] := by
    rw [← p.decompose ip ij jh, mul_one]
    exact u.trans (by simpa only [zero_add] using v.symm.add_right (Q^i))
  rw [pow_succ] at z
  have hq := p.large
  exact Nat.ModEq.mul_left_cancel' (pow_ne_zero _ (by omega : Q ≠ 0))
    (Nat.ModEq.add_left_cancel' _ z)

theorem prime_collision {i j r : ℕ} (ip : 0 < i) (ij : i < j) (jh : j ≤ h)
    (hr : r.Prime) (hd : r ∣ reduced Q b i j) : ¬r ∣ Q ∧ b i ≡ b j [MOD r] := by
  refine ⟨fun e => hr.not_dvd_one (((p.residue ip ij jh).dvd_iff e).mp hd),?_⟩
  have z := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (Q^i))
  rw [p.decompose ip ij jh]
  simpa only [add_zero] using z.add_left (b j)

theorem endpoint {i j : ℕ} (ip : 0 < i) (ij : i < j) (jh : j < h) :
    (b i).Coprime (reduced Q b i j) := by
  apply Nat.coprime_of_dvd
  intro r hr div hd
  obtain ⟨nd,c⟩ := p.prime_collision ip ij jh.le hr hd
  have a : b i ≡ b h [MOD r] := by rw [p.last]; exact Nat.modEq_zero_iff_dvd.mpr div
  exact jh.ne (p.avoid i j i h ij jh.le (ij.trans jh) le_rfl le_rfl r hr nd c a).2

theorem pairwise {i j k l : ℕ} (ip : 0 < i) (ij : i < j) (jh : j ≤ h)
    (kp : 0 < k) (kl : k < l) (lh : l ≤ h) (ne : (i,j) ≠ (k,l)) :
    (reduced Q b i j).Coprime (reduced Q b k l) := by
  apply Nat.coprime_of_dvd
  intro r hr d1 d2
  obtain ⟨nd,c1⟩ := p.prime_collision ip ij jh hr d1
  obtain ⟨_,c2⟩ := p.prime_collision kp kl lh hr d2
  rcases le_total i k with e|e
  · obtain ⟨rfl,rfl⟩ := p.avoid i j k l ij jh kl lh e r hr nd c1 c2
    exact ne rfl
  · obtain ⟨rfl,rfl⟩ := p.avoid k l i j kl lh ij jh e r hr nd c2 c1
    exact ne rfl
end Pattern
end LargeGaps
