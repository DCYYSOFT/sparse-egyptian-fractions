import LargeGaps.Multiplicity
import LargeGaps.Occupation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace LargeGaps
open Finset Filter
open scoped Topology

def Good (c C : ℝ) (N x : ℕ) : Prop :=
  N ≤ x ∧ (x : ℝ) + 1 ≤ c*N ∧ HasFactor N C x ∧ HasFactor N C (x+1)

/-- All constants and the finite list of affine output maps are fixed before the
exponent loss is chosen. The weight, its support and the events may vary with N. -/
structure DataAt (c C : ℝ) (g m d : ℕ) (f : Fin d → ℕ → ℕ)
    (D t a κ b : ℝ) (N : ℕ) where
  s : Finset ℕ
  w : ℕ → ℝ
  U : ℕ → Finset ℕ
  X : ℕ → ℕ → ℝ
  Y : ℕ → ℕ → ℝ
  nonneg : ∀ i ∈ s, 0 ≤ w i
  one : ∑ i ∈ s, w i = 1
  small : ∀ i ∈ s, w i ≤ b
  labels : ∀ i ∈ s, U i ⊆ range g
  hit : ∀ j ∈ range g, ∀ i ∈ s, X j i ≤ occupied U j i * Y j i
  first : ∀ j ∈ range g, a ≤ mean s w (X j)
  second : ∀ j ∈ range g, mean s w (fun i => (Y j i - D)^2) ≤ t^2
  witness : ∀ i ∈ s, ∀ x ∈ U i, ∀ y ∈ U i,
    x+m ≤ y → y+m ≤ x+g → ∃ j, Good c C N (f j i)

def SieveInput : Prop :=
  ∀ c : ℝ, 8/3 < c → ∃ C : ℝ, 1 < C ∧
    ∃ (g m d : ℕ) (f : Fin d → ℕ → ℕ) (D t a κ : ℝ),
    2*m ≤ g ∧ 0 < m ∧ 0 < d ∧ (∀ j, StrictMono (f j)) ∧
    0 < D ∧ 0 < t ∧ 0 < κ ∧ D * (m + κ) ≤ g * (a-t) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      Nonempty (DataAt c C g m d f D t a κ ((N : ℝ)^(-1+η)) N)

theorem extraction (input : SieveInput) : TheoremOne := by
  intro c hc
  obtain ⟨C,hC,g,m,d,f,D,t,a,κ,hg,hm,hd,strict,hD,ht,hκ,margin,avail⟩ := input c hc
  refine ⟨C,hC,?_⟩
  intro ε hε
  have half : 0 < ε/2 := by positivity
  have lim : Tendsto (fun n : ℕ => (n : ℝ)^(-(ε/2)) * (d*(g : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop half).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (d*(g : ℝ))
  apply eventually_atTop.1
  filter_upwards [avail _ half,lim.eventually (gt_mem_nhds hκ),eventually_gt_atTop 0]
    with N data hcap hN
  obtain ⟨z⟩ := data
  obtain ⟨T,sub,mass,edges⟩ := occupation z.s z.w z.U z.X z.Y g m hg hm
    D t a κ _ hD ht z.nonneg z.one z.small z.labels z.hit z.first z.second margin
  have ok (i) (hi : i ∈ T) : ∃ j, Good c C N (f j i) := by
    obtain ⟨x,hx,y,hy,l,r⟩ := edges i hi
    exact z.witness i (sub hi) x hx y hy l r
  obtain ⟨X,fibres,good⟩ := distinct_outputs T f strict _ ok
  refine ⟨X,count_lower (by omega : 0 < g) (by positivity) hd mass ?_ fibres,good⟩
  calc
    _ = ((N : ℝ)^(1-ε) * (N : ℝ)^(-1+ε/2)) * (d * (g : ℝ)) := by ring
    _ = (N : ℝ)^(-(ε/2)) * (d*(g : ℝ)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < N)]
      ring_nf
    _ ≤ κ := le_of_lt hcap

theorem conditional_target (h : SieveInput) : Target := reduction (extraction h)
end LargeGaps
