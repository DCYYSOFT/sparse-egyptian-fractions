import Translation
open Finset

namespace E287

/-- An explicit height budget, equal to P/10. -/
def budget (k a : ℕ) := 100000*k^3*a^2

def ShortTemplate (k a width o : ℕ) (f : ℕ → ℕ) (S : ℕ) : Prop :=
  0 < S ∧ S ≤ f (k-1) ∧
  (∀ i < k, 0 < f i ∧ o.Coprime (f i) ∧ f i < 2^(budget k a)) ∧
  (∀ i j, i < j → j < k → f i < f j ∧ (f j - f i ∣ f i) ∧ (f j - f i ∣ f j) ∧
    S*(j/width - i/width) ≤ f j - f i ∧
    10000*(f j - f i) < 10000*(S*(j/width-i/width)) + S) ∧
  (let D := (range k).lcm f
   f (k-1) ≤ D ∧ o.Coprime D ∧ D < 2^(k * budget k a))

theorem params_of_bits {k a : ℕ} (ha : 100 ≤ a)
    (low : 2^(a-1) < k) (high : k ≤ 2^a) : Params k a := by
  have e : ∀ n : ℕ, 99 ≤ n → 4000*(n+1)^2+1 < 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ 2 n]; nlinarith
  have f := e (a-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at f
  exact ⟨by nlinarith,ha,high,by omega⟩

theorem height_estimate {k a : ℕ} (par : Params k a) :
    roof k a + (k+2)*(roof k a)^(k^2) < 2^(budget k a) := by
  have hk := par.hk
  have ha := par.ha
  have hr : 1 ≤ roof k a := by unfold roof; exact Nat.one_le_two_pow
  have hq : k+3 ≤ 2^(a+2) := by rw [pow_add]; have := par.sz; omega
  have h0 : 1 ≤ k^3 := Nat.one_le_pow 3 k (by omega)
  calc
    _ ≤ (k+3)*roof k a^(k^2) := by
      have he := Nat.pow_le_pow_right hr (show 1 ≤ k^2 by nlinarith)
      rw [pow_one] at he
      linarith
    _ ≤ 2^(a+2) * roof k a^(k^2) := Nat.mul_le_mul_right _ hq
    _ < 2^(budget k a) := by
      unfold roof budget
      rw [← pow_mul, ← pow_add]
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
        (by nlinarith [Nat.mul_le_mul_right (a^2) h0])

private theorem lcm_bound {k a o : ℕ} (hk : 0 < k) (f : ℕ → ℕ)
    (hh : ∀ i < k, 0 < f i ∧ o.Coprime (f i) ∧ f i < 2^(budget k a)) :
    let D := (range k).lcm f
    f (k-1) ≤ D ∧ o.Coprime D ∧ D < 2^(k * budget k a) := by
  let P := ∏ i ∈ range k, f i
  have dp : (range k).lcm f ∣ P := lcm_dvd (fun i hi => dvd_prod_of_mem _ hi)
  have pp : 0 < P := prod_pos (fun i hi => (hh i (mem_range.mp hi)).1)
  have co : o.Coprime P := by
    have aux (s : Finset ℕ) (h : ∀ i ∈ s, o.Coprime (f i)) : o.Coprime (∏ i ∈ s, f i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [prod_insert hi]
        exact (h i (mem_insert_self ..)).mul_right (ih fun j hj => h j (mem_insert_of_mem hj))
    exact aux _ fun i hi => (hh i (mem_range.mp hi)).2.1
  have pos : 0 < (range k).lcm f := Nat.pos_of_dvd_of_pos dp pp
  refine ⟨Nat.le_of_dvd pos (dvd_lcm (mem_range.mpr (by omega))),co.coprime_dvd_right dp,?_⟩
  apply lt_of_le_of_lt (Nat.le_of_dvd pp dp)
  have eq : 2^(k * budget k a) = ∏ _i ∈ range k, 2^(budget k a) := by
    rw [mul_comm k, pow_mul]; simp
  rw [eq]
  unfold P
  have h1 : k = (k-1)+1 := by omega
  conv_lhs => arg 1; rw [h1]
  conv_rhs => arg 1; rw [h1]
  rw [prod_range_succ, prod_range_succ]
  have ht := hh (k-1) (by omega)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ht.2.2
      (show 0 < ∏ i ∈ range (k-1), f i from
        prod_pos (fun i hi => (hh i (by have := mem_range.mp hi; omega)).1)))
  exact Nat.mul_le_mul_right _ (prod_le_prod fun i hi =>
    (hh i (by have := mem_range.mp hi; omega)).2.2.le)

set_option maxHeartbeats 1200000 in
/-- Construct all vertices, even when a prime has to be omitted. -/
theorem short_template {k a width G o : ℕ} (par : Params k a)
    (hw : 0 < width) (hg : 2 ≤ G) (gb : G ≤ 145) (hwk : k = G*width)
    (po : primeChoice k o) : ∃ f S, ShortTemplate k a width o f S := by
  have hk := par.hk
  let g := fun i => i / width
  have gm : Monotone g := fun _ _ h => Nat.div_le_div_right h
  have gb' : ∀ i < k, g i < 145 := fun i hi =>
    lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hw).mpr (by rwa [← hwk])) gb
  obtain ⟨h,H⟩ := select_points par po gm gb' (le_refl k)
  obtain ⟨u,up,ub,unit,good⟩ := translated H gm po
  let f := fun i => h i + u
  have hr : 1 ≤ roof k a := by unfold roof; exact Nat.one_le_two_pow
  have hp : 0 < span k a := by unfold span; positivity
  have hi := H.bound par (le_refl k) gb'
  have bd := edges_upper hr (le_refl k) hi
  have hh : ∀ i < k, 0 < f i ∧ o.Coprime (f i) ∧ f i < 2^(budget k a) := by
    intro i ik
    refine ⟨by unfold f; omega, unit i ik, ?_⟩
    exact lt_of_le_of_lt (Nat.add_le_add (hi i ik)
      (ub.trans (Nat.mul_le_mul_left (k+2) bd))) (height_estimate par)
  refine ⟨f,space k a,by unfold space; positivity, ?_,hh,?_,lcm_bound (by omega) f hh⟩
  · have wle : 1 ≤ g (k-1) := (Nat.le_div_iff_mul_le hw).mpr (by have := Nat.mul_le_mul_right width hg; omega)
    have v := Nat.mul_le_mul_left (space k a) wle
    have e := (H.box (k-1) (by omega)).1
    unfold base at e
    dsimp [f]
    omega
  intro i j ij jk
  have lt := H.inc gm i j ij jk
  have de : f j - f i = h j - h i := by unfold f; omega
  have pd : f j - f i ∣ f j := by rw [de]; exact good i j ij jk
  have pd' : f j - f i ∣ f i := by
    have ht : f i ≤ f j := by unfold f; omega
    have dd := Nat.dvd_sub pd (dvd_refl (f j-f i))
    rwa [Nat.sub_sub_self ht] at dd
  refine ⟨by unfold f; omega,pd',pd,?_⟩
  obtain ⟨i1,i2⟩ := H.box i (by omega)
  obtain ⟨j1,j2⟩ := H.box j jk
  unfold base at i1 i2 j1 j2
  have m1 := Nat.mul_le_mul_left (span k a) (show i+1 ≤ j from ij)
  have m2 := Nat.mul_le_mul_left (span k a) (show j+1 ≤ k from jk)
  have m3 := Nat.mul_le_mul_left (span k a) (show 1 ≤ k by omega)
  have add : space k a * (j/width - i/width) + space k a * g i = space k a * g j := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (show i/width ≤ j/width from gm ij.le)]
  have dd := Nat.sub_add_cancel lt.le
  rw [de]
  have eq : space k a = 1000000*k*span k a := rfl
  constructor <;> nlinarith

end E287
