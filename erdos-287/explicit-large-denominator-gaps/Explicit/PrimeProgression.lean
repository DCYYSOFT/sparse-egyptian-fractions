import Explicit.OffFiber
namespace Explicit.Design
open Geometry Finset LargeGaps Real Filter
open scoped Topology
noncomputable section
variable {k H p M B : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

def discrepancy (a : Label k) (N : ℕ) (E : ℕ → ℝ) :=
  ∀ q ∈ levels N, (D.baseMod a).Coprime q → p.Coprime q →
    ∀ r : ℕ, r.Coprime (D.baseMod a*q) →
      |along (D.endpoint a N D.start) (D.endpoint a N D.stop) (D.baseMod a*q) r thetaWeight -
        D.S.slope a * (D.width*N) / (D.baseMod a*q).totient| ≤ E q

theorem finite_prime (m : onset H ≤ M) (a : Label k) (E : ℕ → ℝ)
    (nn : ∀ q, 0 ≤ E q) (u : D.discrepancy a (scale M) E) (z : D.ceiling (scale M) ≤ B) :
    |D.primeLog l (scale M) a - D.primeFactor a (scale M) *
      signedMean true (D.poolAt B) (D.sectionAt l (D.oneOrder a)) (log (scale M))⁻¹| ≤
      ∑ q ∈ levels (scale M), copies H q * E q := by
  let e := D.oneOrder a
  let N := scale M
  let g := fun n => thetaWeight (D.F n a)
  let G := fun f : D.poolAt B → Pick (Fin (H-1)) =>
    (∑ n ∈ D.offEvent e f N, g n) - D.primeFactor a N / (D.joint f).totient
  have v : ∀ n ∈ D.grid N, g n ≠ 0 → D.sieveSum l N n = D.removed l e N n := by
    intro n t h
    apply D.remove_prime l m a t
    by_contra c
    exact h (ite_eq_right c)
  have h : 1 < N := by unfold N;have := (onset_room D.large m).1;omega
  refine le_trans (le_of_eq ?_) (D.fiber_error l e h G E nn ?_)
  · unfold primeLog
    rw [D.off_expanded l e z g v,signedMean,mul_sum,← sum_sub_distrib]
    apply congrArg (|·|)
    apply sum_congr rfl
    intro f _
    simp only [G,offCoeff,Lines.pairedCoeff,denom,ite_true,joint,e,N,g,div_eq_mul_inv]
    ring
  · intro f t
    have w := D.off_along e f 0 N thetaWeight
    simp only [e,D.right_one] at w
    obtain ⟨r,c,y⟩ := w
    have b : (D.baseMod a).Coprime (D.joint f) := (D.slope_ext (D.joint_coprime f).symm a).symm
    have j := u _ t b (D.joint_omit f) r c
    rw [Nat.totient_mul b,Nat.cast_mul,← div_div] at j
    unfold G g e
    rw [y]
    exact j

theorem low_of_progressions (m : onset H ≤ M) (a : Label k) (E : ℕ → ℝ)
    (nn : ∀ q, 0 ≤ E q) (u : D.discrepancy a (scale M) E)
    (t : 10^18 * (∑ q ∈ levels (scale M), copies H q * E q) ≤
      log (scale M)*(D.energy m l).J) :
    |(D.weights l (scale M)).raw (indicator D a)/(D.energy m l).J-1| ≤ 0.000000000000001 := by
  apply D.low_transfer l m
  apply le_trans _ t
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_of_tendsto (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (D.prime_limit l (D.oneOrder a) m))).abs
  filter_upwards [eventually_ge_atTop (D.ceiling (scale M))] with B h
  exact D.finite_prime l m a E nn u h
end
end Explicit.Design
