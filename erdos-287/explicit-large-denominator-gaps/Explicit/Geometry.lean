import Explicit.Graph
namespace Explicit
namespace Geometry
def residue (x : Vertex) : ℕ :=
  if x.val < 7 then 6 else if x.val < 14 then 8 else if x.val < 21 then 9 else 12

theorem residue_range : ∀ x, 1 ≤ residue x ∧ residue x ≤ 12 := by decide +kernel

theorem orientations : ∀ x y, (y-x : Vertex).val ∈ ([7,8,10,12,14,16,18,19] : List ℕ) →
    (x.val < y.val ∨ y.val < x.val) ∧ (x-y).val ∈ ([7,8,10,12,14,16,18,19] : List ℕ) := by
  decide +kernel

theorem edge_facts : ∀ x y, (y-x : Vertex).val ∈ ([7,8,10,12,14,16,18,19] : List ℕ) →
    x.val < y.val → x.val + 7 ≤ y.val ∧ y.val ≤ x.val + 19 ∧
      residue x < residue y ∧ (residue y - residue x) ∣ residue x ∧
      (residue y - residue x) ∣ residue y := by decide +kernel

noncomputable section
def d : ℝ := 9503 / 180614
def z (x : Vertex) : ℝ := (1 + x.val*d)⁻¹
def near (x : Vertex) (u : ℝ) := |u - z x| ≤ 0.0000001

theorem z_bounds (x : Vertex) : 0.4 ≤ z x ∧ z x ≤ 1 := by
  have a : (x.val:ℝ) ≤ 25 := by exact_mod_cast Nat.le_of_lt_succ x.isLt
  unfold z d
  rw [le_inv_comm₀ (by norm_num) (by positivity),inv_le_comm₀ (by positivity) (by norm_num)]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) x.val]

theorem near_bounds {x : Vertex} {u : ℝ} (h : near x u) : 0.39 ≤ u ∧ u ≤ 2 := by
  obtain ⟨a,b⟩ := abs_le.mp h
  obtain ⟨c,e⟩ := z_bounds x
  constructor <;> linarith

theorem inverse_error {x : Vertex} {u : ℝ} (h : near x u) :
    |u⁻¹ - (1+x.val*d)| ≤ 0.000001 := by
  have a : 0.15 ≤ u * z x := by
    have b := (near_bounds h).1
    linarith [mul_le_mul b (z_bounds x).1 (by norm_num) (by linarith)]
  rw [show 1+x.val*d = (z x)⁻¹ by simp [z],inv_sub_inv (by linarith [(near_bounds h).1])
    (by linarith [(z_bounds x).1]),abs_div,abs_sub_comm,abs_of_pos (by linarith : 0 < u * z x)]
  apply (div_le_iff₀ (by linarith)).mpr
  exact (show |u-z x| ≤ 0.0000001 from h).trans (by linarith)

theorem reciprocal_edge {x y : Vertex} {u v : ℝ} (e : linked x y) (lt : x.val < y.val)
    (hx : near x u) (hy : near y v) : 1.0000001/2.716 < v⁻¹-u⁻¹ ∧ v⁻¹-u⁻¹ < 1 := by
  obtain ⟨a,b,_⟩ := edge_facts x y e lt
  have c : (x.val:ℝ) + 7 ≤ y.val := by exact_mod_cast a
  have f : (y.val:ℝ) ≤ x.val + 19 := by exact_mod_cast b
  obtain ⟨p,q⟩ := abs_le.mp (inverse_error hx)
  obtain ⟨r,s⟩ := abs_le.mp (inverse_error hy)
  unfold d at *
  constructor <;> linarith
end
end Geometry
end Explicit
