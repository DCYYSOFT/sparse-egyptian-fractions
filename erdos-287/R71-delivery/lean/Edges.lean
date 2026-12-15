import Residues
open Finset
namespace E287

def edges (t : ℕ) (h : ℕ → ℕ) := ∏ j ∈ range t, ∏ i ∈ range j, (h j - h i)

theorem edges_pos {t : ℕ} {h : ℕ → ℕ} (inc : ∀ i j, i < j → j < t → h i < h j) :
    0 < edges t h :=
  prod_pos fun j hj => prod_pos fun i hi =>
    Nat.sub_pos_of_lt (inc i j (mem_range.mp hi) (mem_range.mp hj))

theorem edge_dvd {t i j : ℕ} (h : ℕ → ℕ) (hij : i < j) (hj : j < t) :
    h j - h i ∣ edges t h :=
  (dvd_prod_of_mem (fun l => h j - h l) (mem_range.mpr hij)).trans
    (dvd_prod_of_mem (fun r => ∏ l ∈ range r, (h r - h l)) (mem_range.mpr hj))

theorem edge_prime {p t : ℕ} {h : ℕ → ℕ} (hp : p.Prime) (hd : p ∣ edges t h) :
    ∃ i j, i < j ∧ j < t ∧ p ∣ h j - h i := by
  unfold edges at hd
  rw [(Nat.prime_iff.mp hp).dvd_finsetProd_iff] at hd
  obtain ⟨j,hj,hj'⟩ := hd
  rw [(Nat.prime_iff.mp hp).dvd_finsetProd_iff] at hj'
  obtain ⟨i,hi,hi'⟩ := hj'
  exact ⟨i,j,mem_range.mp hi,mem_range.mp hj,hi'⟩

theorem edges_upper {t k U : ℕ} {h : ℕ → ℕ} (hu : 1 ≤ U) (ht : t ≤ k)
    (bd : ∀ i < t, h i ≤ U) : edges t h ≤ U^(k^2) := by
  calc
    _ ≤ ∏ _j ∈ range t, U^k := by
      apply prod_le_prod
      intro j hj
      have jt := mem_range.mp hj
      calc
        _ ≤ ∏ _i ∈ range j, U := prod_le_prod fun i _ => (Nat.sub_le _ _).trans (bd j jt)
        _ = U^j := by simp
        _ ≤ U^k := Nat.pow_le_pow_right hu (by omega)
    _ = (U^k)^t := by simp
    _ ≤ U^(k^2) := by rw [← pow_mul,pow_two k]; exact Nat.pow_le_pow_right hu (Nat.mul_le_mul_left _ ht)

theorem factor_count {e n : ℕ} (he : 0 < e) (hi : e ≤ 2^n) :
    e.primeFactors.card ≤ n := by
  have b : 2^e.primeFactors.card ≤ e := calc
    _ = ∏ _p ∈ e.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ e.primeFactors, p := prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ e := Nat.le_of_dvd he (Nat.prod_primeFactors_dvd e)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (b.trans hi)

structure Params (k a : ℕ) : Prop where
  hk : 100 ≤ k
  ha : 100 ≤ a
  sz : k ≤ 2^a
  wide : 4000*a^2+1 < k

def span (k a : ℕ) := 2^(3000*k*a^2)
def roof (k a : ℕ) := 2^(4000*k*a^2)
def space (k a : ℕ) := 1000000*k*span k a
def base (k a : ℕ) (g : ℕ → ℕ) (i : ℕ) := space k a * g i + span k a * i

def primeChoice (k o : ℕ) := o = 1 ∨ o.Prime ∧ 4*k < o

structure Prefix (k a o : ℕ) (g h : ℕ → ℕ) (t : ℕ) : Prop where
  box : ∀ i < t, base k a g i ≤ h i ∧ h i < base k a g i + span k a
  codes : ∀ i < t, smallCode k i (h i)
  clean : ∀ i j, i < j → j < t → o.Prime → ¬ o ∣ h j - h i
  unique : ∀ p : ℕ, p.Prime → 4*k < p → ∀ i j u v, i < j → j < t → u < v → v < t →
    p ∣ h j - h i → p ∣ h v - h u → j = v

variable {k a o t : ℕ} {g h : ℕ → ℕ}

theorem Prefix.inc (H : Prefix k a o g h t) (gm : Monotone g) :
    ∀ i j, i < j → j < t → h i < h j := by
  intro i j ij jt
  apply lt_of_lt_of_le (H.box i (by omega)).2
  apply le_trans _ (H.box j jt).1
  unfold base
  have b := Nat.mul_le_mul_left (span k a) (show i+1 ≤ j from ij)
  rw [Nat.mul_succ] at b
  have c := Nat.mul_le_mul_left (space k a) (gm ij.le)
  omega

theorem Prefix.bound (H : Prefix k a o g h t) (par : Params k a) (ht : t ≤ k)
    (gb : ∀ i < k, g i < 145) : ∀ i < t, h i ≤ roof k a := by
  intro i hi
  have hk := par.hk
  have ha := par.ha
  have pp : 30+a ≤ 1000*k*a^2 := by
    have ak : a ≤ k*a^2 := by
      have h1 : 1 ≤ k := by omega
      exact le_trans (show a ≤ a^2 by nlinarith) (Nat.le_mul_of_pos_left (a^2) h1)
    nlinarith
  have h1 := gb i (by omega)
  have e := (H.box i hi).2
  calc
    _ ≤ span k a * (1000000*k*g i + i + 1) := by
      unfold base space at e
      linarith
    _ ≤ span k a * (2^30*k) := by
      apply Nat.mul_le_mul_left
      nlinarith
    _ ≤ span k a * (2^30*2^a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ par.sz)
    _ ≤ roof k a := by
      unfold span roof
      rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

theorem span_big (par : Params k a) :
    (4*k).factorial * 2^(1000*k*a^2) ≤ span k a := by
  have ha := par.ha
  have b : 4*k ≤ 2^(2+a) := by rw [pow_add]; exact Nat.mul_le_mul_left 4 par.sz
  calc
    _ ≤ (2^(2+a))^(4*k)*2^(1000*k*a^2) :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left b _))
    _ ≤ span k a := by
      unfold span
      rw [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have q : (2+a)*4+1000*a^2 ≤ 3000*a^2 := by nlinarith
      linarith [Nat.mul_le_mul_left k q]

theorem forbidden_bound (par : Params k a) (H : Prefix k a o g h t)
    (ht : t ≤ k) (gm : Monotone g) (gb : ∀ i < k, g i < 145) :
    (insert o (edges t h).primeFactors).card ≤ k^4 := by
  have hk := par.hk
  have e := edges_upper (h:=h) (U:=roof k a) (by unfold roof; exact Nat.one_le_two_pow)
    ht (H.bound par ht gb)
  unfold roof at e
  rw [← pow_mul] at e
  have c := factor_count (edges_pos (H.inc gm)) e
  have mw := Nat.mul_le_mul_left (k^3) par.wide.le
  have k3 : 1 ≤ k^3 := Nat.one_le_pow 3 k (by omega)
  apply le_trans (card_insert_le _ _)
  nlinarith

end E287
