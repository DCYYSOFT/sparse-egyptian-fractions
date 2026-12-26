import LargeGaps.Index
import LargeGaps.Interval
namespace LargeGaps
open Finset Filter

structure Family (h : ℕ) where
  A : ℕ → ℕ
  B : ℕ → ℕ
  slope : ∀ i, 0 < i → i ≤ h → 0 < A i
  primitive : ∀ i, 0 < i → i ≤ h → (A i).Coprime (B i)
  distinct : ∀ i j, 0 < i → i < j → j ≤ h → A i*B j ≠ A j*B i
  admissible : ∀ p : ℕ, p.Prime → ∃ n < p, ∀ i, 0 < i → i ≤ h → ¬p ∣ A i*n+B i

def Family.val {h : ℕ} (s : Family h) (i n : ℕ) := s.A i*n+s.B i

def groups (g k : ℕ) (s : Family (g*k)) (n : ℕ) : Finset ℕ :=
  (range g).filter fun j => ∃ r : Fin k, (s.val (label j r) n).Prime

theorem geometry {c : ℝ} (hc : 8/3 < c) (p : Parameters c) (k : ℕ) :
    ∃ (s : Family (p.g*k)) (a b C : ℝ) (d : ℕ) (f : Fin d → ℕ → ℕ),
      0 < a ∧ a < b ∧ 1 < C ∧ 0 < d ∧ (∀ j, StrictMono (f j)) ∧
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, a*N < n → (n:ℝ) ≤ b*N →
      ∀ x ∈ groups p.g k s n, ∀ y ∈ groups p.g k s n,
        x+p.m ≤ y → y+p.m ≤ x+p.g → ∃ j, Good c C N (f j n) := by
  obtain ⟨s,K,η,hs,kp,et,edges,dist⟩ :=
    layout hc p (p.g*k+1) (groupOf k) (group_mono k)
  obtain ⟨u,_,r⟩ := s.root
  obtain ⟨a,b,C,ap,ab,cp,win⟩ := r.window kp (by linarith : 0 < c) et dist
  let S : Family (p.g*k) :=
    { A := s.A
      B := fun i => s.B i u
      slope := fun i hi ih => s.Apos hi (by omega)
      primitive := fun i hi ih => r.primitive hi (by omega)
      distinct := fun i j hi ij jh => r.determinant hi ij (by omega)
      admissible := by
        intro q hq
        obtain ⟨n,hn,x⟩ := r.admissible q hq
        exact ⟨n,hn,fun i hi ih => x i hi (by omega)⟩ }
  refine ⟨S,a,b,C,s.E.card+1,s.outputs u,ap,ab,cp,Nat.succ_pos _,r.outputs_strict,?_⟩
  filter_upwards [win] with N hN
  intro n lo hi x hx y hy l h
  obtain ⟨gx,i,fi⟩ := mem_filter.mp hx
  obtain ⟨gy,j,fj⟩ := mem_filter.mp hy
  have xy : x < y := by have := p.hm; omega
  have he : (label x i,label y j) ∈ s.E := by
    apply edges _ _ (label_bounds (mem_range.mp gx) i).1 (labels_ordered xy i j)
      (label_bounds (mem_range.mp gy) j).2
    · rwa [group_label,group_label]
    · rwa [group_label,group_label]
  exact Frame.output_exists he (hN n lo hi _ he fi fj)
end LargeGaps
