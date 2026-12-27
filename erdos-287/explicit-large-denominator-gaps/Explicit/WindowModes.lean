import Explicit.WindowPeriod
namespace LargeGaps.Effective
open Finset FourierTransform
open scoped SchwartzMap
noncomputable section
theorem count_ap (f : 𝓢(ℝ, ℂ)) {K : ℝ} (w : WindowBound f K) :
    ∃ C : ℝ, C = (K+K)*(∑' l : ℤ, 1/(l:ℝ)^2) ∧ 0 ≤ C ∧ ∀ (A R d q : ℕ) [NeZero q], q = A*R → 0 < d →
    ∀ (B n₀ : ℤ) (N : ℕ), 0 < N → R*d ≤ N^2 →
    |(-2*Real.pi)*(B/((A:ℝ)*N))| ≤ 1 →
    ∀ c : ZMod q, c = A*n₀+B → IsUnit c →
    let w : ℝ := N/((R:ℝ)*d)
    let b : ℝ := B/((A:ℝ)*N)
    let j := (d:ZMod q)⁻¹*c
    ‖apSum f A R d B n₀ N -
      (if d.Coprime q then (w:ℂ)*(∫ x : ℝ, f x) +
        (∑ l ∈ Icc 1 (N^4), term f b w j (1*(l:ℤ))) +
        (∑ l ∈ Icc 1 (N^4), term f b w j (-1*(l:ℤ))) else 0)‖ ≤ C/(N:ℝ)^29 := by
  obtain ⟨C,eqC,hc,h⟩ := Effective.short_period f  w
  refine ⟨C,by rw [eqC],hc,?_⟩
  intro A R d q nq eq dp B n₀ N np size hb c ec unit w b j
  subst q
  by_cases hd : d.Coprime (A*R)
  · rw [ite_eq_left hd,← zero_term f b w j,← signs (N^4) (term f b w j)]
    apply h A R d dp B n₀ N (by positivity) (by exact_mod_cast size) hb
      (ZMod.unitOfCoprime d hd) (ZMod.coe_unitOfCoprime ..) j _ _ (outside_cut N)
    unfold j
    rw [ec]; rfl
  · rw [ite_eq_right hd,sub_zero]
    rw [ec] at unit
    have zero : apSum f A R d B n₀ N = 0 := by
      unfold apSum
      refine Eq.trans ?_ (show (∑' _ : ℤ, (0:ℂ)) = 0 by simp)
      apply tsum_congr
      intro n
      exact ite_eq_right (fun v => hd (unit_class unit v.1 v.2))
    rw [zero,norm_zero]
    positivity
theorem count_mode (f : 𝓢(ℝ, ℂ)) {K : ℝ} (w : WindowBound f K) :
    ∃ C : ℝ, C = (K+K)*(∑' l : ℤ, 1/(l:ℝ)^2) ∧ 0 ≤ C ∧ ∀ (N A R m d : ℕ), 0 < N → 0 < A → 0 < R → 0 < m → 0 < d →
    R*m*d ≤ N^2 → ∀ (B n₀ : ℤ), |(-2*Real.pi)*(B/((A:ℝ)*N))| ≤ 1 →
    ∀ c : (j : ℕ) → ZMod (A*R*j), c m = A*n₀+B → IsUnit (c m) →
    ‖apSum f A (R*m) d B n₀ N - (mainTerm f N A R m d +
      signedSum f N A R B c 1 m d + signedSum f N A R B c (-1) m d)‖ ≤ C/(N:ℝ)^29 := by
  obtain ⟨C,eqC,hc,h⟩ := Effective.count_ap f  w
  refine ⟨C,by rw [eqC],hc,fun N A R m d np ap rp mp dp size B n₀ hb c ec unit => ?_⟩
  have nz : A*R*m ≠ 0 := by positivity
  let : NeZero (A*R*m) := ⟨nz⟩
  have e := h A (R*m) d (A*R*m) (mul_assoc ..) dp B n₀ N np size hb (c m) ec unit
  by_cases hd : d.Coprime (A*R*m)
  · simpa only [mainTerm,signedSum,mode,dite_eq_left nz,ite_eq_left hd,Nat.cast_mul] using e
  · simpa only [mainTerm,signedSum,mode,dite_eq_left nz,ite_eq_right hd,sum_const_zero,
      add_zero] using e
theorem config_error (f : 𝓢(ℝ, ℂ)) {K : ℝ} (w : WindowBound f K) :
    ∃ C : ℝ, C = (K+K)*(∑' l : ℤ, 1/(l:ℝ)^2) ∧ 0 ≤ C ∧ ∀ {N : ℕ} {P R₀ F : ℝ}, 0 < N → ∀ D : Config N P R₀ F,
      ‖D.actual f - D.main f‖ ≤ ‖D.osc f 1‖ + ‖D.osc f (-1)‖ +
        (⌊P⌋₊:ℝ)^4*(C/(N:ℝ)^29) := by
  obtain ⟨C,eqC,hc,h⟩ := Effective.count_mode f  w
  refine ⟨C,by rw [eqC],hc,?_⟩
  intro N P R₀ F np D
  let g (m d : ℕ) := mainTerm f N D.A D.R m d +
      signedSum f N D.A D.R D.B D.cls 1 m d + signedSum f N D.A D.R D.B D.cls (-1) m d
  have e : ‖D.actual f - D.eval4 g‖ ≤ (⌊P⌋₊:ℝ)^4*(C/(N:ℝ)^29) := by
    refine expand_error (M := D.M) D.u D.v D.s D.t
      (fun m d => apSum f D.A (D.R*m) d D.B (D.n m) N) g
      (B := C/(N:ℝ)^29) (by positivity) D.un D.vn D.sn D.tn ?_
    intro m hm d hd
    exact h N D.A D.R m d np D.ap D.rp (mem_Icc.mp (D.moduli hm)).1 (mem_Icc.mp hd).1
      (D.small hm hd) D.B (D.n m) D.shift D.cls rfl (D.unit m hm)
  have eq : D.eval4 g = D.main f + D.osc f 1 + D.osc f (-1) := by
    unfold Config.eval4 g Config.main Config.osc
    rw [expand_four_add _ _ _ _ _ _ (fun m d => mainTerm f N D.A D.R m d +
      signedSum f N D.A D.R D.B D.cls 1 m d) (signedSum f N D.A D.R D.B D.cls (-1)),
      expand_four_add _ _ _ _ _ _ (mainTerm f N D.A D.R) (signedSum f N D.A D.R D.B D.cls 1)]
    rfl
  have id : D.actual f - D.main f =
      (D.osc f 1 + D.osc f (-1)) + (D.actual f - D.eval4 g) := by rw [eq]; abel
  rw [id]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) e)
end
end LargeGaps.Effective
