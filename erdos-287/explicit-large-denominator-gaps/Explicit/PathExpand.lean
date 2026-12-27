import Explicit.LongExpand
import Explicit.PathAverage
namespace Explicit.Design
open Geometry LargeGaps Real Finset
open scoped Classical
noncomputable section
variable {k H p q B N T : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (e : Order k H 2) (i j : Fin 2)
def selectedLong (q : ℕ) (V : ℕ → ℝ) (n : ℕ) :=
  if q ∣ D.F n (e (.inr i)) then V n else 0

theorem path_expand (v : q = 1 ∨ q.Prime) (u : q.Coprime D.modulus)
    (w : FourWeights N) (V : ℕ → ℝ)
    (rep : ∀ n, q ∣ D.F n (e (.inr i)) → w.matchesAt D e i j V q n)
    (b : D.longCeiling T ≤ B) (Z : ℕ → ℂ) :
    (∑ f : D.PathIndex B q, (D.pathWeight l e N f:ℂ) *
      ∑ n ∈ Ioc 0 T, D.pathEval e i j f w n * Z n) =
    ∑ n ∈ D.fullGrid T, (D.selectedLong e i q
      (fun x => D.removed l e N x ^ 2 * V x) n:ℂ) * Z n := by
  simp only [fullGrid,sum_filter,mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro n h
  have a : ∀ i, D.F n i ≤ B := fun i =>
    (le_sup (f := D.F n) (mem_univ i)).trans ((le_sup (f := fun n => univ.sup (D.F n)) h).trans b)
  simp only [pathEval,D.path_product]
  by_cases r : n ≡ D.c [MOD D.modulus]
  · by_cases d : q ∣ D.F n (e (.inr i))
    · have t := rep n d
      unfold FourWeights.matchesAt at t
      rw [ite_eq_left r,selectedLong,ite_eq_left d,removed,sq (LargeGaps.sieveSum _ _ _),
        twin_sieve (D.path_isolated e i v u d a)]
      simp only [longPass,r,d,and_true,true_and,t,pathWeight,Complex.ofReal_mul,
        Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,sum_mul,
        ite_mul,mul_ite,zero_mul,mul_zero,mul_assoc]
    · simp [longPass,r,d,selectedLong]
  · simp [longPass,r]
end
end Explicit.Design
