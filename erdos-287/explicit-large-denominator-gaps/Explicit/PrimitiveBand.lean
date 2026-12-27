import Explicit.DiscretePrimitive
namespace Explicit.Lattice.Rays.Cert
open Real Finset Mark Filter Topology
noncomputable section

def prefixAt (i k : Entry) (m : ℕ) (A : ℤ) :=
  ∑ n ∈ range (endIndex A m), mixed i k (((n:ℝ)+1)/m)/((n:ℝ)+1)
def segment (i k : Entry) (A B : ℤ) (m : ℕ) := prefixAt i k m B-prefixAt i k m A
theorem unit_pos : 0 < unitScale := by unfold unitScale;norm_num

variable {A B : ℤ} {m : ℕ}
theorem end_mono (h : A ≤ B) (m : ℕ) : endIndex A m ≤ endIndex B m :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Int.cast_le.mpr h) unit_pos.le) (by positivity))

theorem inside (h : 0 < A) (e : A ≤ B) (p : 0 < m) {n : ℕ}
    (t : n ∈ Ico (endIndex A m) (endIndex B m)) :
    (A:ℝ) ≤ unitScale/m*((n:ℝ)+1) ∧ unitScale/m*((n:ℝ)+1) ≤ B := by
  have a := unit_pos
  have b : 0 < B := h.trans_le e
  have y := mem_Ico.mp t
  have u := (Nat.floor_lt (by positivity : 0 ≤ (A:ℝ)/unitScale*m)).mp
    (show endIndex A m < n+1 by omega)
  have v := (Nat.le_floor_iff (by positivity : 0 ≤ (B:ℝ)/unitScale*m)).mp
    (show n+1 ≤ endIndex B m by omega)
  rw [Nat.cast_add_one] at u v
  field_simp at u v ⊢
  constructor <;> linarith

theorem segment_eq (i k : Entry) (h : 0 < A) (e : A ≤ B) (p : 0 < m)
    (u : (net A B i k).ok = true) :
    segment i k A B m = factor i k*
      (partialAt (net A B i k) m (endIndex B m)-partialAt (net A B i k) m (endIndex A m)) := by
  unfold segment prefixAt
  rw [← sum_Ico_eq_sub _ (end_mono e m),← sum_Ico_sub _ (end_mono e m),mul_sum]
  refine sum_congr rfl fun n t => ?_
  obtain ⟨a,b⟩ := inside h e p t
  have z := net_eq a b i k u
  have w : unitScale/m*((n:ℝ)+1)/unitScale = ((n:ℝ)+1)/m := by
    have := unit_pos
    field_simp
  rw [w] at z
  rw [step_poly,z,mul_div_assoc]

theorem segment_limit (i k : Entry) (h : 0 < A) (e : A ≤ B)
    (u : (net A B i k).ok = true) :
    Tendsto (segment i k A B) atTop (𝓝 (factor i k*
      (primitiveAt (net A B i k) B-primitiveAt (net A B i k) A))) := by
  apply (((primitive_limit _ (h.trans_le e)).sub (primitive_limit _ h)).const_mul (factor i k)).congr'
  filter_upwards [eventually_gt_atTop 0] with m p
  exact (segment_eq i k h e p u).symm
end
end Explicit.Lattice.Rays.Cert
