import LargeGaps.Forms
namespace LargeGaps.Frame
open Finset
variable {s : Frame} {u : ℕ}

theorem Root.unit_slope (r : s.Root u) {p n i : ℕ} (hp : p.Prime)
    (ip : 0 < i) (ih : i < s.h) (zero : p ∣ s.F i u n) :
    p.Coprime (s.A i) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro div
  have bd : p ∣ s.B i u := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left div n)).mpr zero
  exact hp.not_dvd_one (by
    have h := Nat.dvd_gcd div bd
    rwa [show Nat.gcd (s.A i) (s.B i u) = 1 from r.primitive ip ih] at h)

theorem Root.unique (r : s.Root u) {p n m i : ℕ} (hp : p.Prime)
    (ip : 0 < i) (ih : i < s.h) (zero : p ∣ s.F i u n) (other : p ∣ s.F i u m) :
    n ≡ m [MOD p] := by
  have he := (Nat.modEq_zero_iff_dvd.mpr zero).trans (Nat.modEq_zero_iff_dvd.mpr other).symm
  unfold F at he
  exact Nat.ModEq.cancel_left_of_coprime (r.unit_slope hp ip ih zero)
    (Nat.ModEq.add_right_cancel' _ he)

theorem Root.admissible (r : s.Root u) (p : ℕ) (hp : p.Prime) :
    ∃ n < p, ∀ i, 0 < i → i < s.h → ¬p ∣ s.F i u n := by
  by_cases sm : p ≤ s.h
  · refine ⟨0,hp.pos,?_⟩
    intro i ip ih zero
    have dv : p ∣ s.b i := (s.small _ hp sm).trans (by simpa using s.pat.power_dvd ip ih.le)
    exact (hp.coprime_iff_not_dvd.mp (r.unit_slope hp ip ih zero)) (dvd_mul_of_dvd_left dv _)
  by_contra! none
  have select : ∀ n, ∃ i, n < p → 0 < i ∧ i < s.h ∧ p ∣ s.F i u n := by
    intro n
    by_cases hn : n < p
    · obtain ⟨i,hi⟩ := none n hn
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun e => (hn e).elim⟩
  choose f hf using select
  have size : (range p).card ≤ (range s.h).card := by
    apply card_le_card_of_injOn f
    · intro n hn
      exact mem_range.mpr (hf n (mem_range.mp hn)).2.1
    · intro n hn m hm e
      obtain ⟨ip,ih,z⟩ := hf n (mem_range.mp hn)
      have y := (hf m (mem_range.mp hm)).2.2
      rw [← e] at y
      exact (r.unique hp ip ih z y).eq_of_lt_of_lt (mem_range.mp hn) (mem_range.mp hm)
  exact sm (by simpa using size)

theorem Root.determinant (r : s.Root u) {i j : ℕ} (ip : 0 < i) (ij : i < j) (jh : j < s.h) :
    s.A i * s.B j u ≠ s.A j * s.B i u := by
  have e (x) : s.I x * s.A x = s.b x * s.P := by
    unfold A
    rw [mul_left_comm,s.split]
  have z (x) : s.I x * s.B x u = s.b x*u+1 := Nat.mul_div_cancel' (r.integral _)
  intro bad
  have h : (s.I i * s.A i) * (s.I j * s.B j u) = (s.I j * s.A j) * (s.I i * s.B i u) := by
    linear_combination s.I i * s.I j * bad
  rw [e,e,z,z] at h
  have hlt := Nat.mul_lt_mul_of_pos_right (s.pat.descending i j ip ij jh.le) s.Ppos
  linarith
end LargeGaps.Frame
