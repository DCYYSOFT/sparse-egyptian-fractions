import LargeGaps.Geometry
import LargeGaps.Budget
namespace LargeGaps
open Filter Finset
noncomputable section

def primeScore {g k : ℕ} (s : Family (g*k)) (scale : ℝ) (j : ℕ) (l : Fin k) (n : ℕ) : ℝ :=
  if (s.val (label j l) n).Prime then 1/scale else 0

/-- Moment estimates for an arbitrary fixed admissible system. This statement
has no designated pairs of groups and makes no adjacency assumption. -/
structure Estimates {g k : ℕ} (s : Family (g*k))
    (a b scale corr D Cv u : ℝ) where
  S : ℕ → Finset ℕ
  w : ℕ → ℕ → ℝ
  Y : ℕ → ℕ → Fin k → ℕ → ℝ
  P : ℕ → ℝ
  L : ℕ → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  prime_limit : ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, 1-η ≤ k*P N
  rough_limit : ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, D-Cv*u^2-η ≤ k*L N
  diag_limit : ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, k*A N ≤ 4^((2:ℝ)/u)*D/scale+η
  off_limit : ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, (k:ℝ)^2 * B N ≤ D^2*corr+η
  small : ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ∀ i ∈ S N, w N i ≤ (N:ℝ)^(-1+η)
  valid : ∀ᶠ N in atTop,
    (∀ i ∈ S N, a*N < i ∧ (i:ℝ) ≤ b*N) ∧
    (∀ i ∈ S N, 0 ≤ w N i) ∧ (∑ i ∈ S N, w N i) = 1 ∧ 0 ≤ B N ∧
    ∀ j ∈ range g, ∀ l : Fin k,
    (∀ i ∈ S N, primeScore s scale j l i ≤ Y N j l i) ∧
    P N ≤ mean (S N) (w N) (primeScore s scale j l) ∧
    L N ≤ mean (S N) (w N) (Y N j l) ∧
    mean (S N) (w N) (fun i => Y N j l i ^ 2) ≤ A N ∧
    ∀ r : Fin k, l ≠ r → mean (S N) (w N) (fun i => Y N j l i * Y N j r i) ≤ B N

def AnalyticInput : Prop :=
  ∀ (g m : ℕ) (r δ : ℝ), 0 < m → 2*m ≤ g → (1/r)*m < g →
    1/4 < r → r < 3/11 → 0 < δ → δ < 1/8 →
    (1+11*r)/4+2*δ < 1 → 7*r/2+5*δ/2 < 1 →
    ∃ D Cv : ℝ, 0 < D ∧ D*m < g ∧ 0 ≤ Cv ∧
    ∀ u : ℝ, 0 < u → u < 1 → 2*δ+2*r+u < 1 →
    ∃ scale corr : ℕ → ℝ, Tendsto scale atTop atTop ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, corr k ≤ 1+η) ∧
    ∀ᶠ k in atTop, ∀ (s : Family (g*k)) (a b : ℝ), 0 < a → a < b →
      Nonempty (Estimates s a b (scale k) (corr k) D Cv u)

theorem passage (input : AnalyticInput) : CoordinateInput := by
  intro c hc
  obtain ⟨p⟩ := parameters hc
  obtain ⟨D,Cv,hd,hD,hv,cut⟩ := input p.g p.m p.r p.δ p.hm p.hg p.odds
    p.rl p.ru p.dp p.du p.first p.second
  refine ⟨p.g,p.m,D,p.hg,p.hm,hd,hD,?_⟩
  intro t ht
  obtain ⟨u,hu,hu',budget,small⟩ := choose_cut hd hv ht
    (show 2*p.δ+2*p.r < 1 by linarith [p.du,p.ru])
  obtain ⟨scale,corr,grow,lim,all⟩ := cut u hu hu' budget
  have ok := large_k (A := 4^((2:ℝ)/u)*D) ht small grow lim
  obtain ⟨k,hk,room⟩ := (all.and ok).exists
  obtain ⟨s,a,b,C,d,f,ha,hab,hC,hpos,strict,win⟩ := geometry hc p k
  obtain ⟨z⟩ := hk s a b ha hab
  refine ⟨C,hC,k,d,f,hpos,strict,?_⟩
  intro η hη
  have control := large_N k ht hd room z.prime_limit z.rough_limit z.diag_limit z.off_limit
  filter_upwards [control,win,z.small η hη,z.valid] with N hN window atom valid
  obtain ⟨inside,nn,one,pos,bounds⟩ := valid
  refine ⟨{ s := z.S N, w := z.w N, U := groups p.g k s,
            X := primeScore s (scale k), Y := z.Y N,
            nonneg := nn, one := one, small := atom, labels := fun _ _ => filter_subset _ _,
            hit := ?_, P := z.P N, L := z.L N, A := z.A N, B := z.B N, pos := pos,
            first := fun j hj l => (bounds j hj l).2.1,
            low := fun j hj l => (bounds j hj l).2.2.1,
            diag := fun j hj l => (bounds j hj l).2.2.2.1,
            off := fun j hj l => (bounds j hj l).2.2.2.2,
            primeBound := hN.1, error := hN.2,
            witness := fun n hn => window n (inside n hn).1 (inside n hn).2 }⟩
  intro j hj l i hi
  by_cases e : j ∈ groups p.g k s i
  · simpa [occupied,e] using (bounds j hj l).1 i hi
  · have np : ¬(s.val (label j l) i).Prime :=
      fun h => e (mem_filter.mpr ⟨hj,l,h⟩)
    simp [occupied,e,primeScore,np]

theorem count_from_moments (h : AnalyticInput) : TheoremOne :=
  extraction (aggregate_input (passage h))

theorem gaps_from_moments (h : AnalyticInput) : Target := reduction (count_from_moments h)
end
end LargeGaps
