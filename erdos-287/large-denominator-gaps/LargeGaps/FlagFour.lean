import LargeGaps.FourSum
import LargeGaps.FlagAP
namespace LargeGaps.Route
open Finset Lines
open scoped Classical SchwartzMap
noncomputable section
variable {ι κ : Type*} {L : Lines ι} {w c P T : ℕ} {S : Finset (Above w)}
  (D : Route L κ w c) (f : S → Pick κ) (u : ℕ → ℂ)

theorem flag_four (n P : ℕ) :
    expand_four P (D.routes f P) u u u u (D.flag f n) =
      if D.pass f n then divisorSum P u (L.eval n D.i)^2 * divisorSum P u (L.eval n D.j)^2
      else 0 := by
  have e (a b : ℕ) :
      doubleWeight (Icc 1 P) u u (fun x y =>
        if x.lcm y ∈ D.routes f P then D.flag f n (x.lcm y) (a.lcm b) else 0) =
      if D.pass f n ∧ a.lcm b ∣ L.eval n D.i then divisorSum P u (L.eval n D.j)^2 else 0 := by
    have z (x : ℕ) (hx : x ∈ Icc 1 P) (y : ℕ) (hy : y ∈ Icc 1 P) :
        (if x.lcm y ∈ D.routes f P then D.flag f n (x.lcm y) (a.lcm b) else 0) =
        D.flag f n (x.lcm y) (a.lcm b) := by
      split
      · rfl
      · rename_i h
        exact (D.flag_off f (lcm_range hx hy) h _ _).symm
    trans doubleWeight (Icc 1 P) u u (fun x y => D.flag f n (x.lcm y) (a.lcm b))
    · exact sum_congr rfl (fun x hx => sum_congr rfl (fun y hy =>
        congrArg (fun t => u x*u y*t) (z x hx y hy)))
    split
    · rename_i h
      simp only [flag,h.1,h.2,true_and,and_true]
      exact double_square _
    · rename_i h
      have off (m : ℕ) : D.flag f n m (a.lcm b) = 0 := ite_eq_right
        (fun t => h ⟨t.1.1,t.2⟩)
      simp [doubleWeight,off]
  unfold expand_four
  simp_rw [e]
  by_cases ok : D.pass f n
  · rw [ite_eq_left ok,← double_square (L.eval n D.i)]
    simp only [doubleWeight,ok,true_and,sum_mul,mul_assoc,ite_mul,one_mul,zero_mul]
  · simp [doubleWeight,ok]

theorem four_actual (ψ : 𝓢(ℝ,ℂ)) {N : ℕ} (h : inCycle ψ N T) :
    (∑ n ∈ Ioc 0 T, expand_four P (D.routes f P) u u u u (D.flag f n) * ψ ((n:ℝ)/N)) =
    expand_four P (D.routes f P) u u u u (fun m d =>
      apSum ψ (L.A D.i) (pathMod f*m) d (L.B D.i) (D.residue f m) N) := by
  rw [four_sum]
  exact four_congr (fun _ hm d _ => D.flag_ap f hm d ψ h)

theorem four_main (ψ : 𝓢(ℝ,ℂ)) (N : ℕ) (tp : 0 < T)
    (period : ∀ m ∈ D.routes f P, ∀ d ∈ Icc 1 (P^2), pathMod f*m*d ∣ T) :
    (∑ n ∈ Ioc 0 T, expand_four P (D.routes f P) u u u u (D.flag f n) *
      ((N:ℂ)/T * ∫ x : ℝ, ψ x)) =
    expand_four P (D.routes f P) u u u u (mainTerm ψ N (L.A D.i) (pathMod f)) := by
  rw [four_sum]
  apply four_congr
  intro m hm d hd
  rw [← sum_mul]
  exact D.flag_main f hm (mem_Icc.mp hd).1 (period m hm d hd) tp ψ N
end
end LargeGaps.Route
