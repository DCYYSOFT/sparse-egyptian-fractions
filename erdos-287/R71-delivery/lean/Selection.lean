import Edges
open Finset
namespace E287
variable {k a o t : ℕ} {g h : ℕ → ℕ}

theorem new_point (par : Params k a) (H : Prefix k a o g h t)
    (ht : t < k) (gm : Monotone g) (gb : ∀ i < k, g i < 145) :
    ∃ z, (base k a g t ≤ z ∧ z < base k a g t + span k a) ∧ smallCode k t z ∧
      ∀ p : ℕ, p.Prime → 4*k < p → (p = o ∨ p ∣ edges t h) →
        ∀ i < t, ¬p ∣ z - h i := by
  let s := (insert o (edges t h).primeFactors).filter (fun p => p.Prime ∧ 4*k < p)
  let l := base k a g t
  let b := fun p => (range t).image fun i => remDiff p (h i) l % p
  have h1 : valid k b s := by
    intro p hp
    obtain ⟨_,pr,lt⟩ := mem_filter.mp hp
    refine ⟨pr,by omega,?_,?_⟩
    · exact card_image_le.trans ((card_range t).le.trans ht.le)
    · intro r hr
      obtain ⟨i,_,rfl⟩ := mem_image.mp hr
      exact Nat.mod_lt _ pr.pos
  have cc : ∀ p ∈ s, (4*k).factorial.Coprime p := by
    intro p hp
    exact coprime_fact (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
  have h2 : s.card ≤ k^4 :=
    (card_filter_le ..).trans (forbidden_bound par H ht.le gm gb)
  obtain ⟨w,hw⟩ := small_exists k t
  obtain ⟨x,hx,xe,safe⟩ := avoid_many (c:=remDiff (4*k).factorial w l)
    (by have := par.hk; omega) (by have := par.ha; omega)
    par.sz h1 (Nat.factorial_pos _) cc h2 (span_big par)
  have e : l+x ≡ w [MOD (4*k).factorial] :=
    (xe.add_left l).trans (remDiff_spec _ _ _ (Nat.factorial_pos _))
  refine ⟨l+x,⟨Nat.le_add_right _ _,Nat.add_lt_add_left hx l⟩,small_transfer ht hw e,?_⟩
  intro p pr lt usep i hi pd
  have hp : p ∈ s := by
    apply mem_filter.mpr
    refine ⟨mem_insert.mpr (usep.imp_right fun hd =>
      Nat.mem_primeFactors.mpr ⟨pr,hd,(edges_pos (H.inc gm)).ne'⟩),pr,lt⟩
  have order : h i ≤ l+x := by
    have e1 := (H.box i hi).2
    have e2 := Nat.mul_le_mul_left (space k a) (gm hi.le)
    have e3 := Nat.mul_le_mul_left (span k a) (show i+1 ≤ t from hi)
    rw [Nat.mul_succ] at e3
    unfold l base
    unfold base at e1
    omega
  have eq := (Nat.modEq_iff_dvd' order).mpr pd
  have bad : remDiff p (h i) l ≡ x [MOD p] :=
    Nat.ModEq.add_left_cancel' l ((remDiff_spec p (h i) l pr.pos).trans eq)
  exact safe p hp (mem_image.mpr ⟨i,mem_range.mpr hi,bad⟩)

theorem select_points (par : Params k a) (po : primeChoice k o)
    (gm : Monotone g) (gb : ∀ i < k, g i < 145) (ht : t ≤ k) :
    ∃ h, Prefix k a o g h t := by
  induction t with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
    all_goals intros; omega
  | succ t ih =>
    obtain ⟨h,H⟩ := ih (by omega)
    obtain ⟨z,hz,code,avoid⟩ := new_point par H ht gm gb
    let y := fun i => if i=t then z else h i
    have old (i) (hi : i<t) : y i = h i := ite_eq_right hi.ne
    have now : y t = z := ite_eq_left rfl
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · rw [old i hi]; exact H.box i hi
      · rwa [now]
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · rw [old i hi]; exact H.codes i hi
      · rwa [now]
    · intro i j ij hj pp
      rw [old i (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
      · rw [old j hj]; exact H.clean i j ij hj pp
      · rw [now]
        obtain rfl|hp := po
        · exact False.elim (Nat.not_prime_one pp)
        exact avoid _ pp hp.2 (.inl rfl) _ ij
    · intro p pr pbig i j u v ij jt uv vt e1 e2
      rw [old i (by omega)] at e1
      rw [old u (by omega)] at e2
      rcases Nat.lt_succ_iff_lt_or_eq.mp jt with jt|rfl
      · rw [old j jt] at e1
        rcases Nat.lt_succ_iff_lt_or_eq.mp vt with vt|rfl
        · rw [old v vt] at e2
          exact H.unique p pr pbig i j u v ij jt uv vt e1 e2
        · rw [now] at e2
          exact False.elim (avoid p pr pbig (.inr (e1.trans (edge_dvd h ij jt))) _ uv e2)
      · rw [now] at e1
        rcases Nat.lt_succ_iff_lt_or_eq.mp vt with vt|rfl
        · rw [old v vt] at e2
          exact False.elim (avoid p pr pbig (.inr (e2.trans (edge_dvd h uv vt))) _ ij e1)
        · rfl

end E287
