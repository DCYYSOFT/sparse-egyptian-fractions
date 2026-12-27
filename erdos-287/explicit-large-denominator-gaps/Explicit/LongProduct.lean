import Explicit.LongDouble
import Explicit.LongFlag
namespace Explicit.Design
open Geometry LargeGaps Finset
open scoped Classical SchwartzMap
noncomputable section
variable {k H p q B P N T : ℕ} (D : Design k H p) (e : Order k H 2) (i j : Fin 2)
variable (f : D.PathIndex B q) (u v s t : ℕ → ℂ)
theorem path_product (n P : ℕ) :
    expand_four P (D.routesLong e i f P) u v s t (D.pathFlag e i j f n) =
      if D.longPass e i f n then
        divisorSum P u (D.F n (e (.inr j))) * divisorSum P v (D.F n (e (.inr j))) *
        (divisorSum P (restrictQ q s) (D.F n (e (.inr i))) *
        divisorSum P (restrictQ q t) (D.F n (e (.inr i)))) else 0 := by
  have g (a b : ℕ) :
      doubleWeight (Icc 1 P) s t (fun x y =>
        if x.lcm y ∈ D.routesLong e i f P then D.pathFlag e i j f n (x.lcm y) (a.lcm b) else 0) =
      if D.longPass e i f n ∧ a.lcm b ∣ D.F n (e (.inr j)) then
        divisorSum P (restrictQ q s) (D.F n (e (.inr i))) *
        divisorSum P (restrictQ q t) (D.F n (e (.inr i))) else 0 := by
    trans doubleWeight (Icc 1 P) s t (fun x y => D.pathFlag e i j f n (x.lcm y) (a.lcm b))
    · refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      dsimp only
      split
      · rfl
      · rename_i h
        rw [D.flag_off e i j f (lcm_range hx hy) h]
    split
    · rename_i h
      simp only [pathFlag,h.1,h.2,true_and]
      exact long_double _ _ _ _ _
    · rename_i h
      have off (m : ℕ) : D.pathFlag e i j f n m (a.lcm b) = 0 := ite_eq_right
        (fun r => h ⟨r.1.1,r.2.1⟩)
      simp [doubleWeight,off]
  unfold expand_four
  simp_rw [g]
  by_cases ok : D.longPass e i f n
  · rw [ite_eq_left ok,← mixed_product (D.F n (e (.inr j)))]
    simp only [doubleWeight,ok,true_and,sum_mul,mul_assoc,ite_mul,one_mul,zero_mul]
  · simp [doubleWeight,ok]
end
end Explicit.Design
