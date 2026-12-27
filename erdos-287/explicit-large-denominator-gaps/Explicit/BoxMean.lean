import Explicit.BoxLevel
namespace Explicit.Design
open Geometry Finset LargeGaps Real Filter Products Distribution
open scoped Topology
noncomputable section
variable {k H p M B : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

def boxFactor (a : Label k) (N : ℕ) (ws : List Window) :=
  (∑ n ∈ Ioc ⌊D.endpoint a N D.start⌋₊ ⌊D.endpoint a N D.stop⌋₊, coeff ws n) /
    (D.baseMod a).totient

set_option maxRecDepth 8192 in
theorem finite_box (m : onset H ≤ M) (a : Label k) (ws : List Window)
    (valids : ∀ w ∈ ws, valid (scale M) w) (hi : ws.length ≤ 2*10^70)
    (support : ∀ n, coeff ws n ≠ 0 → rough (scale M) n) (z : D.ceiling (scale M) ≤ B) :
    |(D.weights l (scale M)).raw (fun n => coeff ws (D.F n a)) - D.boxFactor a (scale M) ws *
      signedMean true (D.poolAt B) (D.sectionAt l (D.oneOrder a)) (log (scale M))⁻¹| ≤
      ∑ q ∈ levels (scale M), copies H q * D.boxErr a (scale M) ws q := by
  let e := D.oneOrder a
  let N := scale M
  let g := fun n => coeff ws (D.F n a)
  let G := fun f : D.poolAt B → Pick (Fin (H-1)) =>
    (∑ n ∈ D.offEvent e f N, g n) - D.boxFactor a N ws / (D.joint f).totient
  have v : ∀ n ∈ D.grid N, g n ≠ 0 → D.sieveSum l N n = D.removed l e N n := by
    intro n _ h
    apply D.remove_rough l m e
    intro i
    have u : i = 0 := Subsingleton.elim _ _
    rw [u,show e (.inr 0) = a from D.right_one a 0]
    exact support _ h
  have h : 1 < N := by unfold N;have := (onset_room D.large m).1;omega
  refine le_trans (le_of_eq ?_) (D.fiber_error l e h G (D.boxErr a N ws)
    (err_nn _ _ _ _ _ _) ?_)
  · rw [D.off_expanded l e z g v,signedMean,mul_sum,← sum_sub_distrib]
    apply congrArg (|·|)
    apply sum_congr rfl
    intro f _
    simp only [G,offCoeff,Lines.pairedCoeff,denom,ite_true,joint,e,N,g,div_eq_mul_inv]
    ring
  · intro f t
    have w := D.off_along e f 0 N (coeff ws)
    simp only [e,D.right_one] at w
    obtain ⟨r,c,y⟩ := w
    have b : (D.baseMod a).Coprime (D.joint f) := (D.slope_ext (D.joint_coprime f).symm a).symm
    have j := product_ap D.large m (design_span D m a) valids hi (low_level D m a t)
      ((D.slope_ext D.coprime a).mul_right (D.joint_omit f)) c (D.base_small m a)
      (D.joint_squarefree f) b
    rw [Nat.totient_mul b,Nat.cast_mul,← div_div] at j
    unfold G g e
    rw [y]
    exact j
end
end Explicit.Design
