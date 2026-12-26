import LargeGaps.Poisson
import LargeGaps.Affine
namespace LargeGaps
open FourierTransform
open scoped SchwartzMap
noncomputable section

def kernel (f : 𝓢(ℝ, ℂ)) (b ξ : ℝ) : ℂ :=
  𝓕 f ξ * Complex.exp (-2*Real.pi*Complex.I*ξ*b)

theorem period (f : 𝓢(ℝ, ℂ)) (A R d : ℕ) [NeZero (A*R)] (dp : 0 < d)
    (B n₀ : ℤ) {N : ℝ} (hp : 0 < N)
    (u : (ZMod (A*R))ˣ) (hu : (u : ZMod (A*R)) = d)
    (j : ZMod (A*R)) (hj : j = ((u⁻¹ : (ZMod (A*R))ˣ) : ZMod (A*R)) * (A*n₀+B)) :
    (∑' n : ℤ, if (R:ℤ) ∣ n-n₀ ∧ (d:ℤ) ∣ A*n+B then f (n/N) else 0) =
    ∑' l : ℤ, ((N/(R*d):ℝ):ℂ) * kernel f (B/(A*N)) (l*N/(R*d)) *
      ZMod.stdAddChar ((l:ZMod (A*R))*j) := by
  obtain ⟨x,hx,h⟩ := affine_class A R d B n₀ u hu j hj
  have ap := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (A*R)))
  have rp := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (A*R)))
  let g (t : ℤ) := x+R*d*t
  let F (n : ℤ) := if (R:ℤ) ∣ n-n₀ ∧ (d:ℤ) ∣ A*n+B then f (n/N) else 0
  have gi : Function.Injective g := fun _ _ e =>
    mul_left_cancel₀ (by positivity : (R:ℤ)*d ≠ 0) (add_left_cancel e)
  have supp : Function.support F ⊆ Set.range g := by
    intro n hn
    apply (h n).mp
    by_contra bad
    exact hn (ite_eq_right bad)
  change (∑' n, F n) = _
  rw [← gi.tsum_eq supp]
  let a : ℝ := R*d/N
  have ha : 0 < a := by unfold a; positivity
  apply Eq.trans _ ((poisson f ha j (B/((A*R:ℕ)*d:ℝ))).trans _)
  · apply tsum_congr
    intro t
    unfold F
    rw [ite_eq_left ((h _).mpr ⟨t,rfl⟩)]
    congr 1
    have hx' : (A:ℝ)*x+B = d*(j.val:ℝ) := by exact_mod_cast hx
    unfold g a
    push_cast
    field_simp
    linear_combination hx'
  · apply tsum_congr
    intro l
    rw [show a⁻¹ = N/(R*d) by unfold a; rw [inv_div],
        show (l:ℝ)/a = l*N/(R*d) by unfold a; field_simp]
    unfold kernel
    rw [← mul_assoc]
    congr 2
    push_cast
    congr 1
    have hn : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp [hn]
end
end LargeGaps
