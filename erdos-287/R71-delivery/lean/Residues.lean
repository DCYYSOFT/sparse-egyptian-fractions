import Avoid

open Finset
namespace E287
theorem crtFamily (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (e r : ℕ → ℕ) :
    ∃ x : ℕ, ∀ p ∈ s, x ≡ r p [MOD p ^ e p] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s h ih =>
    obtain ⟨y,hy⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have pp := hs p (mem_insert_self ..)
    have cop : Nat.Coprime (p^e p) (∏ q ∈ s, q^e q) := by
      apply Nat.Coprime.pow_left
      apply pp.coprime_iff_not_dvd.mpr
      rw [(Nat.prime_iff.mp pp).dvd_finsetProd_iff]
      rintro ⟨q,hq,hpq⟩
      have he := (Nat.prime_dvd_prime_iff_eq pp (hs q (mem_insert_of_mem hq))).mp
        (pp.dvd_of_dvd_pow hpq)
      exact h (he.symm ▸ hq)
    obtain ⟨x,hp,he⟩ := Nat.chineseRemainder cop (r p) y
    refine ⟨x, fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl|h'
    · exact hp
    · exact (he.of_dvd (dvd_prod_of_mem _ h')).trans (hy q h')

def remDiff (n x y : ℕ) := x+(n-y%n)
theorem remDiff_spec (n x y : ℕ) (hn : 0 < n) : y + remDiff n x y ≡ x [MOD n] := by
  have h : y + (n-y%n) ≡ 0 [MOD n] := by
    have z := (Nat.mod_modEq y n).symm.add_right (n-y%n)
    rw [Nat.add_sub_of_le (Nat.mod_lt y hn).le] at z
    exact z.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl n))
  rw [remDiff,show y + (x+(n-y%n)) = x+(y+(n-y%n)) by omega]
  simpa using h.add_left x

def code (i p : ℕ) := p^(i/(p-1)) * (i%(p-1)+1)
def smallCode (k i z : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 4*k → z ≡ code i p [MOD p^(i/(p-1)+1)]

private theorem prime_power_fact (p n : ℕ) (hp : 0 < p) :
    p^n ∣ (p*n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : p*(n+1) = p*n+(p-1)+1 := by rw [Nat.mul_succ]; omega
    rw [pow_succ,e,Nat.factorial_succ,mul_comm]
    exact Nat.mul_dvd_mul (by rw [← e]; exact Nat.dvd_mul_right _ _)
      (ih.trans (Nat.factorial_dvd_factorial (by omega)))

theorem code_dvd {i k p : ℕ} (h : i < k) (hp : p.Prime) (hk : p ≤ 4*k) :
    p^(i/(p-1)+1) ∣ (4*k).factorial := by
  refine (prime_power_fact _ _ hp.pos).trans (Nat.factorial_dvd_factorial ?_)
  have pp := hp.two_le
  by_cases e : p ≤ 2*k
  · have hh := Nat.div_mul_le_self i (p-1)
    have hz := Nat.mul_le_mul_left (i/(p-1)) (show p ≤ 2*(p-1) by omega)
    nlinarith
  · rw [Nat.div_eq_of_lt (by omega : i < p-1)]
    simpa using hk

theorem small_transfer {k i z x : ℕ} (hi : i < k) (hz : smallCode k i z)
    (h : x ≡ z [MOD (4*k).factorial]) : smallCode k i x := by
  exact fun p hp e => (h.of_dvd (code_dvd hi hp e)).trans (hz p hp e)

theorem small_exists (k i : ℕ) : ∃ x, smallCode k i x := by
  let s := (range (4*k+1)).filter Nat.Prime
  obtain ⟨x,hx⟩ := crtFamily s (fun _ h => (mem_filter.mp h).2)
    (fun p => i/(p-1)+1) (code i)
  exact ⟨x, fun p hp he => hx p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)⟩

theorem small_divides {k i j x y p n : ℕ} (hi : smallCode k i x)
    (hj : smallCode k j y) (h : i < j) (hp : p.Prime) (hb : p ≤ 4*k)
    (he : x ≡ y [MOD p^n]) : p^n ∣ x := by
  have pp := hp.two_le
  have xi := hi p hp hb
  have yj := hj p hp hb
  by_cases le : n ≤ i / (p-1)
  · exact Nat.modEq_zero_iff_dvd.mp ((xi.of_dvd (pow_dvd_pow p (show n ≤ i/(p-1)+1 by omega))).trans
      (Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow p le).trans (Nat.dvd_mul_right _ _))))
  have a := xi.symm.trans (he.of_dvd (pow_dvd_pow p (show i/(p-1)+1 ≤ n by omega)))
  have d := Nat.div_le_div_right (c := p-1) h.le
  have ee := a.trans (yj.of_dvd (pow_dvd_pow p (Nat.succ_le_succ d)))
  have il := Nat.mod_lt i (show 0 < p-1 by omega)
  have jl := Nat.mod_lt j (show 0 < p-1 by omega)
  have pos : p^(i/(p-1)) ≠ 0 := pow_ne_zero _ hp.ne_zero
  unfold code at ee
  rcases eq_or_lt_of_le d with hh|hh
  · rw [← hh,pow_succ] at ee
    have et := (Nat.ModEq.mul_left_cancel' pos ee).eq_of_lt_of_lt (by omega) (by omega)
    have jd := Nat.div_add_mod j (p-1)
    rw [← hh] at jd
    have id := Nat.div_add_mod i (p-1)
    omega
  · have dd : p^(i/(p-1)+1) ∣ p^(j/(p-1)) * (j%(p-1)+1) :=
      (pow_dvd_pow p hh).trans (Nat.dvd_mul_right _ _)
    have mm := ee.trans (Nat.modEq_zero_iff_dvd.mpr dd)
    rw [pow_succ] at mm
    have h0 : p^(i/(p-1)) * (i%(p-1)+1) ≡ p^(i/(p-1)) * 0 [MOD p^(i/(p-1)) * p] :=
      by simpa using mm
    have hv := (Nat.ModEq.mul_left_cancel' pos h0).eq_of_lt_of_lt (by omega) hp.pos
    omega

theorem coprime_fact {p n : ℕ} (hp : p.Prime) (hn : n < p) : n.factorial.Coprime p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    have c := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ n+1 from
      fun h => (not_le.mpr hn) (Nat.le_of_dvd (Nat.succ_pos _) h))
    exact c.symm.mul_left (ih (by omega))

end E287
