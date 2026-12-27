import Explicit.WindowBound
namespace LargeGaps.Effective
open Finset FourierTransform
open scoped SchwartzMap
noncomputable section
theorem frequency (f : 𝓢(ℝ, ℂ)) {K : ℝ} (w : WindowBound f K) :
    ∃ C : ℝ, C = K+K ∧ 0 < C ∧ ∀ {N b w : ℝ}, 0 < N → 1 ≤ N*w → |(-2*Real.pi)*b| ≤ 1 →
      ∀ x : ℝ, N^4 ≤ |x| →
      ‖(w:ℂ)*kernel f b (x*w)‖ ≤ (C/N^29)*(1/x^2) := by
  obtain ⟨C,eqC,hc,h⟩ := Effective.kernel_decay f 12 le_rfl w
  refine ⟨C,by rw [eqC],hc,?_⟩
  intro N b w np lo hb x hx
  have xp := lt_of_lt_of_le (by positivity : 0 < N^4) hx
  have nz := abs_pos.mp xp
  have wp : 0 < w := pos_of_mul_pos_right (zero_lt_one.trans_le lo) np.le
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg wp.le,div_mul_div_comm,mul_one,
    le_div_iff₀ (by positivity)]
  apply le_trans _ (h b hb (x*w)).2.1
  rw [mul_right_comm,← mul_assoc w]
  gcongr
  exact tail_factor np lo hx
theorem short_period (f : 𝓢(ℝ, ℂ)) {K : ℝ} (w : WindowBound f K) :
    ∃ C : ℝ, C = (K+K)*(∑' l : ℤ, 1/(l:ℝ)^2) ∧ 0 ≤ C ∧ ∀ (A R d : ℕ) [NeZero (A*R)], 0 < d →
    ∀ (B n₀ : ℤ) (N : ℝ), 0 < N → (R:ℝ)*d ≤ N^2 →
    |(-2*Real.pi)*(B/(A*N))| ≤ 1 →
    ∀ (u : (ZMod (A*R))ˣ), (u : ZMod (A*R)) = d →
    ∀ (j : ZMod (A*R)), j = ((u⁻¹ : (ZMod (A*R))ˣ) : ZMod (A*R)) * (A*n₀+B) →
    ∀ S : Finset ℤ, (∀ l ∉ S, N^4 ≤ |(l:ℝ)|) →
    ‖(∑' n : ℤ, if (R:ℤ) ∣ n-n₀ ∧ (d:ℤ) ∣ A*n+B then f (n/N) else 0) -
      ∑ l ∈ S, term f (B/(A*N)) (N/(R*d)) j l‖ ≤ C/N^29 := by
  obtain ⟨C,eqC,hc,h⟩ := Effective.frequency f  w
  refine ⟨C*(∑' l : ℤ, 1/(l:ℝ)^2),by rw [eqC],mul_nonneg hc.le (tsum_nonneg fun _ => by positivity),?_⟩
  intro A R d _ dp B n₀ N hp size hb u hu j hj S hs
  have rp := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (A*R)))
  have lo : 1 ≤ N*(N/(R*d)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,← sq]
    exact size
  rw [period f A R d dp B n₀ hp u hu j hj, mul_div_right_comm]
  have eq (l : ℤ) : (l:ℝ)*N/(R*d) = l*(N/(R*d)) := mul_div_assoc .. 
  simp_rw [eq]
  apply truncate S (term f (B/(A*N)) (N/(R*d)) j) (by positivity)
  intro l hl
  unfold term
  rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  exact h hp lo hb l (hs l hl)
end
end LargeGaps.Effective
