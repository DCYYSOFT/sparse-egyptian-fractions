import LargeGaps.Extraction
import LargeGaps.Variance
namespace LargeGaps
open Finset Filter
noncomputable section

/-- Each variable already contains the common normalization 1/(kβ).
The bounds only concern single labels and distinct pairs of labels. -/
structure Coordinates (c C : ℝ) (g m d k : ℕ) (f : Fin d → ℕ → ℕ)
    (D t a b : ℝ) (N : ℕ) where
  s : Finset ℕ
  w : ℕ → ℝ
  U : ℕ → Finset ℕ
  X : ℕ → Fin k → ℕ → ℝ
  Y : ℕ → Fin k → ℕ → ℝ
  nonneg : ∀ i ∈ s, 0 ≤ w i
  one : ∑ i ∈ s, w i = 1
  small : ∀ i ∈ s, w i ≤ b
  labels : ∀ i ∈ s, U i ⊆ range g
  hit : ∀ j ∈ range g, ∀ l i, i ∈ s → X j l i ≤ occupied U j i * Y j l i
  P : ℝ
  L : ℝ
  A : ℝ
  B : ℝ
  pos : 0 ≤ B
  first : ∀ j ∈ range g, ∀ l, P ≤ mean s w (X j l)
  low : ∀ j ∈ range g, ∀ l, L ≤ mean s w (Y j l)
  diag : ∀ j ∈ range g, ∀ l, mean s w (fun i => Y j l i ^ 2) ≤ A
  off : ∀ j ∈ range g, ∀ l r, l ≠ r → mean s w (fun i => Y j l i * Y j r i) ≤ B
  primeBound : a ≤ k * P
  error : k * A + (k : ℝ)^2 * B - 2*D*(k * L) + D^2 ≤ t^2
  witness : ∀ i ∈ s, ∀ x ∈ U i, ∀ y ∈ U i,
    x+m ≤ y → y+m ≤ x+g → ∃ j, Good c C N (f j i)

def Coordinates.aggregate {c C : ℝ} {g m d k : ℕ} {f : Fin d → ℕ → ℕ}
    {D t a b : ℝ} {N : ℕ} (z : Coordinates c C g m d k f D t a b N)
    (hD : 0 ≤ D) (κ : ℝ) : DataAt c C g m d f D t a κ b N where
  s := z.s
  w := z.w
  U := z.U
  X j i := ∑ l, z.X j l i
  Y j i := ∑ l, z.Y j l i
  nonneg := z.nonneg
  one := z.one
  small := z.small
  labels := z.labels
  hit := by
    intro j hj i hi
    rw [mul_sum]
    exact sum_le_sum fun l _ => z.hit j hj l i hi
  first := by
    intro j hj
    apply z.primeBound.trans
    simpa using sum_lower z.s z.w univ (z.X j) z.P (fun l _ => z.first j hj l)
  second := by
    intro j hj
    apply le_trans _ z.error
    simpa using variance_bound z.s z.w univ (z.Y j) D z.L z.A z.B hD z.pos z.one
      (fun l _ => z.low j hj l) (fun l _ => z.diag j hj l)
      (fun l _ r _ => z.off j hj l r)
  witness := z.witness

theorem slack {g m D : ℝ} (hg : 0 < g) (hd : 0 < D) (h : D*m < g) :
    ∃ t κ : ℝ, 0 < t ∧ 0 < κ ∧ D*(m+κ) ≤ g*((1-t)-t) := by
  let t := (g-D*m)/(4*g)
  let κ := (g-D*m)/(2*D)
  have hp : 0 < g-D*m := sub_pos.mpr h
  refine ⟨t,κ,by unfold t; positivity,by unfold κ; positivity,?_⟩
  unfold t κ
  apply le_of_eq
  field_simp
  ring

def CoordinateInput : Prop :=
  ∀ c : ℝ, 8/3 < c → ∃ (g m : ℕ) (D : ℝ), 2*m ≤ g ∧ 0 < m ∧ 0 < D ∧
    D*m < g ∧ ∀ t : ℝ, 0 < t → ∃ C : ℝ, 1 < C ∧
    ∃ (k d : ℕ) (f : Fin d → ℕ → ℕ), 0 < d ∧ (∀ j, StrictMono (f j)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      Nonempty (Coordinates c C g m d k f D t (1-t) ((N : ℝ)^(-1+η)) N)

theorem aggregate_input (h : CoordinateInput) : SieveInput := by
  intro c hc
  obtain ⟨g,m,D,hg,hm,hd,hD,all⟩ := h c hc
  obtain ⟨t,κ,ht,hκ,margin⟩ := slack (by exact_mod_cast (show 0 < g by omega)) hd hD
  obtain ⟨C,hC,k,d,f,dp,strict,z⟩ := all t ht
  refine ⟨C,hC,g,m,d,f,D,t,1-t,κ,hg,hm,dp,strict,hd,ht,hκ,margin,?_⟩
  intro η hη
  filter_upwards [z η hη] with N hN
  exact hN.map fun data => data.aggregate hd.le κ

theorem of_coordinates (h : CoordinateInput) : Target :=
  conditional_target (aggregate_input h)
end
end LargeGaps
