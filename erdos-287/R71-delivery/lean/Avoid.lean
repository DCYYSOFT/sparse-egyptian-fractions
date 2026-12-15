import Foundation
open Finset
namespace E287

/-- Positions in one progression, outside a prescribed set of residues at each prime. -/
def survivors (X D c : ℕ) (b : ℕ → Finset ℕ) (s : Finset ℕ) : Finset ℕ :=
  (range X).filter fun x => x ≡ c [MOD D] ∧ ∀ p ∈ s, x % p ∉ b p

theorem progression_count (X D c : ℕ) (hD : 0 < D) :
    |(((range X).filter fun x => x ≡ c [MOD D]).card : ℝ) - X / (D : ℝ)| ≤ 1 := by
  let t := (range X).filter fun x => x ≡ c [MOD D]
  have up : t.card ≤ X / D + 1 := by
    rw [← card_range (X / D + 1)]
    apply card_le_card_of_injOn (fun x => x / D)
    · intro x hx
      simp only [mem_coe,mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right ((mem_range.mp (mem_filter.mp hx).1).le))
    · intro x hx y hy he
      have hxy : x % D = y % D := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      change x / D = y / D at he
      have h := Nat.div_add_mod x D
      rw [hxy,he,Nat.div_add_mod] at h
      exact h.symm
  have lo : X / D ≤ t.card := by
    rw [← card_range (X / D)]
    apply card_le_card_of_injOn (fun i => D * i + c % D)
    · intro i hi
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
      · have h := Nat.mul_le_mul_left D (show i+1 ≤ X / D from mem_range.mp hi)
        rw [Nat.mul_succ] at h
        have ht := Nat.mod_lt c hD
        have hl := Nat.div_add_mod X D
        dsimp
        omega
      · simp [Nat.ModEq]
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left hD (Nat.add_right_cancel e)
  have hd : 0 < (D:ℝ) := by positivity
  have a : (X:ℝ) < ((X/D : ℕ) + 1 : ℝ) * D := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self (X/D)))
  have b : ((X/D : ℕ):ℝ) * D ≤ X := by exact_mod_cast Nat.div_mul_le_self X D
  have u : (t.card:ℝ) ≤ ((X/D : ℕ):ℝ) + 1 := by exact_mod_cast up
  have l : ((X/D : ℕ):ℝ) ≤ t.card := by exact_mod_cast lo
  change |(t.card:ℝ) - X / (D:ℝ)| ≤ 1
  exact abs_le.mpr ⟨by linarith [(div_lt_iff₀ hd).mpr a],by linarith [(le_div_iff₀ hd).mpr b]⟩

private theorem split_count (X D c p : ℕ) (b : ℕ → Finset ℕ) (s : Finset ℕ)
    (cp : D.Coprime p) (hr : ∀ z ∈ b p, z < p) :
    ((survivors X D c b (insert p s)).card : ℝ) =
    (survivors X D c b s).card -
     ∑ z ∈ b p, ((survivors X (D*p) (Nat.chineseRemainder cp c z).val b s).card : ℝ) := by
  let u := survivors X D c b s
  let v := u.filter (fun x => x % p ∈ b p)
  have sub : survivors X D c b (insert p s) = u.filter (fun x => x%p ∉ b p) := by
    ext x
    simp [u,survivors]
    tauto
  have ee (z) (hz : z ∈ b p) : v.filter (fun x => x%p = z) =
      survivors X (D*p) (Nat.chineseRemainder cp c z).val b s := by
    have mm := (Nat.chineseRemainder cp c z).property
    ext x
    simp only [v,u,survivors,mem_filter,Nat.modEq_and_modEq_iff_modEq_mul cp |>.symm]
    have az : x ≡ (Nat.chineseRemainder cp c z).val [MOD D] ↔ x ≡ c [MOD D] :=
      ⟨fun h => h.trans mm.1, fun h => h.trans mm.1.symm⟩
    have bz : x ≡ (Nat.chineseRemainder cp c z).val [MOD p] ↔ x % p = z := by
      have eq : x ≡ (Nat.chineseRemainder cp c z).val [MOD p] ↔ x ≡ z [MOD p] :=
        ⟨fun h => h.trans mm.2, fun h => h.trans mm.2.symm⟩
      rw [eq,Nat.ModEq,Nat.mod_eq_of_lt (hr z hz)]
    rw [az,bz]
    have hh : x % p = z → x % p ∈ b p := fun e => e.symm ▸ hz
    tauto
  have vv : ∑ z ∈ b p, ((survivors X (D*p) (Nat.chineseRemainder cp c z).val b s).card : ℝ)
      = v.card := by
    calc
      _ = ∑ z ∈ b p, ∑ _x ∈ v with _x%p = z, (1:ℝ) := by
        apply sum_congr rfl
        intro z hz
        rw [ee z hz]; simp
      _ = ∑ _x ∈ v, (1:ℝ) := sum_fiberwise_of_maps_to
        (g := fun x => x%p) (fun _ hx => (mem_filter.mp hx).2) _
      _ = _ := by simp
  rw [sub,vv,eq_sub_iff_add_eq,add_comm]
  exact_mod_cast (card_filter_add_card_filter_not (s := u) (fun x => x%p ∈ b p))

private theorem max_step (s : Finset ℕ) (p : ℕ) (h : p ∈ s) (hp : ∀ z ∈ s, 0 < z)
    (hm : ∀ z ∈ s, z ≤ p) (k : ℕ) :
    ((((s.erase p).card:ℝ) + 1)^(2*k)) * (1+2*(k:ℝ)/p) ≤ ((s.card:ℝ)+1)^(2*k) := by
  have hpos := hp p h
  have hc : s.card ≤ p := by
    rw [← card_range p]
    apply card_le_card_of_injOn (fun z => z-1)
    · intro z hz
      exact mem_range.mpr (by dsimp; have := hm z hz; have := hp z hz; omega)
    · intro a ha b hb he
      dsimp at he
      have := hp a ha
      have := hp b hb
      omega
  have sc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨p,h⟩
  have eq : ((s.erase p).card:ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one h
  rw [eq]
  have e : 2*(k:ℝ)/p ≤ 2*(k:ℝ)/s.card :=
    div_le_div_of_nonneg_left (by positivity) sc (by exact_mod_cast hc)
  have r := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 / (s.card:ℝ) by
      linarith [show 0 < 1 / (s.card:ℝ) by positivity]) (2*k)
  push_cast at r
  rw [mul_one_div] at r
  apply le_trans (mul_le_mul_of_nonneg_left ((add_le_add_right e 1).trans r) (by positivity))
  rw [← mul_pow]
  have cc : (s.card:ℝ)*(1+1/(s.card:ℝ)) = s.card+1 := by field_simp
  rw [cc]

noncomputable def model (b : ℕ → Finset ℕ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1-(b p).card/(p:ℝ))
def valid (k : ℕ) (b : ℕ → Finset ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, p.Prime ∧ 2*k < p ∧ (b p).card ≤ k ∧ ∀ z ∈ b p, z < p


private theorem local_frac {s : Finset ℕ} {k : ℕ} {b : ℕ → Finset ℕ} (hs : valid k b s)
    {p : ℕ} (hp : p ∈ s) : (b p).card / (p:ℝ) ≤ k / (p:ℝ) ∧ (k:ℝ)/p ≤ 1/2 := by
  obtain ⟨h1,h2,h3,_⟩ := hs p hp
  have hh : 0 < (p:ℝ) := by exact_mod_cast h1.pos
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast h3) hh.le, ?_⟩
  rw [div_le_div_iff₀ hh (by norm_num : (0:ℝ)<2)]
  have : 2*(k:ℝ)<p := by exact_mod_cast h2
  linarith

private theorem prod_bounds {s : Finset ℕ} {k : ℕ} {b : ℕ → Finset ℕ} (hs : valid k b s) :
    0 ≤ model b s ∧ model b s ≤ 1 ∧ 1 ≤ model b s * ((s.card:ℝ)+1)^(2*k) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · simp [he,model]
    let p := s.max' hne
    have hp : p ∈ s := max'_mem _ _
    have h0 := ih _ (erase_ssubset hp) (fun z hz => hs z (mem_erase.mp hz).2)
    have pp : ∀ z ∈ s, 0 < z := fun z hz => (hs z hz).1.pos
    have hk := max_step s p hp pp (fun _ hz => le_max' _ _ hz) k
    obtain ⟨hlt,hhalf⟩ := local_frac hs hp
    have an : 0 ≤ (b p).card / (p:ℝ) := by positivity
    have f0 : 0 ≤ 1-(b p).card / (p:ℝ) := by linarith
    have fl : 1 ≤ (1-(b p).card / (p:ℝ)) * (1+2*(k:ℝ)/p) := by
      rw [mul_div_assoc]
      nlinarith [mul_nonneg an (sub_nonneg.mpr hhalf)]
    have eq : model b s = (1-(b p).card / (p:ℝ)) * model b (s.erase p) :=
      (mul_prod_erase s _ hp).symm
    rw [eq]
    refine ⟨mul_nonneg f0 h0.1,le_trans (mul_le_mul_of_nonneg_right (show 1-(b p).card / (p:ℝ) ≤ 1 by linarith) h0.1) (by simpa using h0.2.1),?_⟩
    have h := mul_le_mul h0.2.2 fl (by norm_num) (by linarith [h0.2.2])
    apply le_trans _ (mul_le_mul_of_nonneg_left hk (mul_nonneg f0 h0.1))
    linarith only [h]

set_option maxHeartbeats 1400000 in
/-- An elementary finite sieve with a free truncation depth. -/
theorem finite_sieve {k X D c j : ℕ} {b : ℕ → Finset ℕ} {s : Finset ℕ}
    (hs : valid k b s) (hd : 0 < D) (hc : ∀ p ∈ s, D.Coprime p) :
    |((survivors X D c b s).card : ℝ) - X / (D:ℝ) * model b s| ≤
      X / (D:ℝ) * ((s.card:ℝ)+1)^(2*k) / 2^j + (1+(s.card:ℝ)*k)^j := by
  induction s using Finset.strongInductionOn generalizing j D c with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · simpa [he,survivors,model] using
        ((progression_count X D c hd).trans (show (1:ℝ) ≤ X / (D:ℝ) / 2^j + 1 by
          have : 0 ≤ X / (D:ℝ) / 2^j := by positivity
          linarith))
    cases j with
    | zero =>
      have su : survivors X D c b s ⊆ (range X).filter (fun x => x ≡ c [MOD D]) :=
        fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
      have h : ((survivors X D c b s).card:ℝ) ≤
          (((range X).filter fun x => x ≡ c [MOD D]).card : ℝ) :=
        by exact_mod_cast card_le_card su
      have aa := (abs_le.mp (progression_count X D c hd)).2
      obtain ⟨b0,b1,_⟩ := prod_bounds hs
      have pos : 0 ≤ (X:ℝ)/D := by positivity
      have hi := one_le_pow₀ (show (1:ℝ) ≤ (s.card:ℝ)+1 by simp) (n := 2*k)
      rw [pow_zero,pow_zero,div_one]
      have car : 0 ≤ ((survivors X D c b s).card:ℝ) := by positivity
      apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg pos b0, mul_le_mul_of_nonneg_left hi pos,
        mul_le_mul_of_nonneg_left b1 pos]
    | succ j =>
      let p := s.max' hne
      let u := s.erase p
      have hp : p ∈ s := max'_mem _ _
      obtain ⟨pr,ltp,cap,hr⟩ := hs p hp
      have pp : ∀ z ∈ s, 0 < z := fun z hz => (hs z hz).1.pos
      have hk := max_step s p hp pp (fun _ hz => le_max' _ _ hz) k
      have eq : (u.card:ℝ)+1 = s.card := by exact_mod_cast card_erase_add_one hp
      have g : valid k b u := fun z hz => hs z (mem_erase.mp hz).2
      have cop : ∀ z ∈ u, (D*p).Coprime z := by
        intro z hz
        obtain ⟨hn,hz'⟩ := mem_erase.mp hz
        exact (hc z hz').mul_left ((Nat.coprime_primes pr (hs z hz').1).mpr hn.symm)
      let r := fun z => (Nat.chineseRemainder (hc p hp) c z).val
      have hd' := Nat.mul_pos hd pr.pos
      have h0 := ih u (erase_ssubset hp) (j:=j+1) (c:=c) g hd
        (fun z hz => hc z (mem_erase.mp hz).2)
      have hi := fun z => ih u (erase_ssubset hp) (j:=j) (c:=r z) g hd' cop
      let err := fun z => ((survivors X (D*p) (r z) b u).card : ℝ) -
                            X / ((D*p:ℕ):ℝ) * model b u
      have add : ((survivors X D c b s).card:ℝ) - X / (D:ℝ)*model b s =
          (((survivors X D c b u).card:ℝ) - X / (D:ℝ)*model b u) - ∑ z ∈ b p, err z := by
        have f := split_count X D c p b u (hc p hp) hr
        rw [show insert p u = s from insert_erase hp] at f
        have e : model b s = (1-(b p).card/(p:ℝ))*model b u := (mul_prod_erase s _ hp).symm
        have hp' : 0 < (p:ℝ) := by exact_mod_cast pr.pos
        rw [f,e]
        dsimp only [err,r]
        rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_mul]
        field_simp
        ring
      rw [add]
      apply (abs_sub _ _).trans
      apply (add_le_add h0 ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=b p) fun z _ => hi z))).trans
      rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
      have cn : ((b p).card:ℝ) ≤ k := by exact_mod_cast cap
      have hsize : (1+(u.card:ℝ)*k)^(j+1) + (b p).card*(1+(u.card:ℝ)*k)^j ≤
          (1+(s.card:ℝ)*k)^(j+1) := by
        rw [pow_succ,pow_succ, ← eq]
        calc
          _ ≤ (1+((u.card:ℝ)+1)*k)^j * (1+u.card*k) +
                  (k:ℝ)*(1+((u.card:ℝ)+1)*k)^j := by gcongr <;> linarith
          _ = _ := by ring
      have hmain : (X:ℝ)/D * ((u.card:ℝ)+1)^(2*k) / 2^(j+1) +
           (b p).card * ((X:ℝ)/(D*p)*((u.card:ℝ)+1)^(2*k)/2^j) ≤
           (X:ℝ)/D * ((s.card:ℝ)+1)^(2*k)/2^(j+1) := by
        apply le_trans _ (show (X:ℝ)/D * (((u.card:ℝ)+1)^(2*k)*(1+2*(k:ℝ)/p))/2^(j+1) ≤ _
            from by gcongr)
        apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_right cn (by positivity))
          ((X:ℝ)/D * ((u.card:ℝ)+1)^(2*k) / 2^(j+1)))
        rw [pow_succ]
        have hp' : 0 < (p:ℝ) := by exact_mod_cast pr.pos
        apply le_of_eq
        field_simp
      linarith only [hmain,hsize]


set_option maxHeartbeats 900000 in
/-- Nonempty progression after deleting up to k residue classes per large prime. -/
theorem avoid_many {k a D c X : ℕ} {b : ℕ → Finset ℕ} {s : Finset ℕ}
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hsz : k ≤ 2^a) (hs : valid k b s)
    (hd : 0 < D) (hc : ∀ p ∈ s, D.Coprime p)
    (hcard : s.card ≤ k^4) (hx : D * 2^(1000*k*a^2) ≤ X) :
    ∃ x < X, x ≡ c [MOD D] ∧ ∀ p ∈ s, x % p ∉ b p := by
  let j := 40*k*a
  let z := (X:ℝ)/D
  let v := ((s.card:ℝ)+1)^(2*k)
  have pv : 0 < v := by unfold v; positivity
  have pd : 0 < (D:ℝ) := by exact_mod_cast hd
  have sz1 : s.card + 1 ≤ 2^(5*a) := by
    calc
      _ ≤ 2^(a*4) + 1 := by rw [pow_mul]; gcongr; exact hcard.trans (by gcongr)
      _ ≤ 2^(a*4+1) := by rw [pow_succ]; have : 1 ≤ 2^(a*4) := Nat.one_le_two_pow; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have sz2 : 1+s.card*k ≤ 2^(6*a) := by
    calc
      _ ≤ (s.card+1)*k := by nlinarith
      _ ≤ 2^(5*a)*2^a := Nat.mul_le_mul sz1 hsz
      _ = _ := by rw [← pow_add]; ring_nf
  have v1 : v ≤ (2:ℝ)^(10*k*a) := by
    have h : (s.card:ℝ)+1 ≤ 2^(5*a) := by exact_mod_cast sz1
    calc
      _ ≤ ((2:ℝ)^(5*a))^(2*k) := by unfold v; gcongr
      _ = _ := by rw [← pow_mul]; ring_nf
  have vv : v*v*4 ≤ (2:ℝ)^j := by
    calc
      _ ≤ 2^(10*k*a)*(2:ℝ)^(10*k*a)*2^2 := by gcongr; norm_num
      _ = (2:ℝ)^(10*k*a+10*k*a+2) := by rw [pow_add,pow_add]
      _ ≤ _ := by apply pow_le_pow_right₀ (by norm_num); dsimp [j]; nlinarith
  have zz : (2:ℝ)^(1000*k*a^2) ≤ z := by
    apply (le_div_iff₀ pd).mpr
    rw [mul_comm]
    exact_mod_cast hx
  have pz : 0 < z := lt_of_lt_of_le (by positivity) zz
  have rem : (1+(s.card:ℝ)*k)^j*v*4 ≤ z := by
    have h : 1+(s.card:ℝ)*k ≤ (2:ℝ)^(6*a) := by exact_mod_cast sz2
    apply le_trans _ zz
    calc
      _ ≤ ((2:ℝ)^(6*a))^j*2^(10*k*a)*2^2 := by gcongr; norm_num
      _ = (2:ℝ)^(6*a*j+10*k*a+2) := by rw [pow_add,pow_add,pow_mul (2:ℝ) (6*a) j]
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        dsimp [j]
        have h1 : 1 ≤ k*a := Nat.mul_pos hk ha
        have h2 : k*a ≤ k*a^2 := Nat.mul_le_mul_left k (by nlinarith)
        nlinarith
  have er := finite_sieve (X:=X) (c:=c) (j:=j) hs hd hc
  have bound : z*v/2^j*v ≤ z/4 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<4)]
    linarith only [mul_le_mul_of_nonneg_left vv pz.le]
  have me : z ≤ z*model b s*v := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right pz.le (prod_bounds hs).2.2
  have h1 := mul_le_mul_of_nonneg_right (abs_le.mp er).1 pv.le
  have pos : 0 < ((survivors X D c b s).card:ℝ)*v := by
    change -(z*v/2^j+(1+(s.card:ℝ)*k)^j)*v ≤
      (((survivors X D c b s).card:ℝ) - z*model b s)*v at h1
    linarith only [h1,bound,me,rem,pz]
  have pos' := pos_of_mul_pos_left pos pv.le
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (survivors X D c b s).card by exact_mod_cast pos')
  exact ⟨x, mem_range.mp (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

end E287
