import LargeGaps.Truncate
namespace LargeGaps
open scoped SchwartzMap
noncomputable section

def term {q : ℕ} [NeZero q] (f : 𝓢(ℝ, ℂ)) (b w : ℝ) (j : ZMod q) (l : ℤ) :=
  (w:ℂ) * kernel f b (l*w) * ZMod.stdAddChar ((l:ZMod q)*j)

theorem short_period (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A R d : ℕ) [NeZero (A*R)], 0 < d →
    ∀ (B n₀ : ℤ) (N : ℝ), 0 < N → (R:ℝ)*d ≤ N^2 →
    |(-2*Real.pi)*(B/(A*N))| ≤ 1 →
    ∀ (u : (ZMod (A*R))ˣ), (u : ZMod (A*R)) = d →
    ∀ (j : ZMod (A*R)), j = ((u⁻¹ : (ZMod (A*R))ˣ) : ZMod (A*R)) * (A*n₀+B) →
    ∀ S : Finset ℤ, (∀ l ∉ S, N^4 ≤ |(l:ℝ)|) →
    ‖(∑' n : ℤ, if (R:ℤ) ∣ n-n₀ ∧ (d:ℤ) ∣ A*n+B then f (n/N) else 0) -
      ∑ l ∈ S, term f (B/(A*N)) (N/(R*d)) j l‖ ≤ C/N^29 := by
  obtain ⟨C,hc,h⟩ := frequency f
  refine ⟨C*(∑' l : ℤ, 1/(l:ℝ)^2),mul_nonneg hc.le (tsum_nonneg fun _ => by positivity),?_⟩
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
end LargeGaps
