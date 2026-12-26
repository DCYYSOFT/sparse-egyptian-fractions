import LargeGaps.Mode
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

def modes (f : 𝓢(ℝ, ℂ)) (b N : ℝ) (σ : ℤ) (r R G : ℕ) (c : (m : ℕ) → ZMod (r*m))
    (M L X Y : Finset ℕ) (w u v : ℕ → ℂ) :=
  ∑ m ∈ M, ∑ l ∈ L, ∑ x ∈ X, ∑ y ∈ Y,
    w m * (u x*v y*mode f b N σ r R c m (G*x*y) l)

theorem mode_region (f : 𝓢(ℝ, ℂ)) (b N P Z R₀ F : ℝ) (σ : ℤ) (B r R G : ℕ)
    (c : (m : ℕ) → ZMod (r*m)) (M L X Y : Finset ℕ) (w u v : ℕ → ℂ)
    (hb : |(-2*Real.pi)*b| ≤ 1) (np : 0 < N) (hs : σ = 1 ∨ σ = -1)
    (rp : 0 < r) (rr : 0 < R) (gp : 0 < G)
    (up : 2*(r:ℝ) ≤ R₀) (budget : 2*r*(N/(R*G)) ≤ F/Z)
    (hm : bounded M B) (hl : bounded L B) (hx : bounded X B) (hy : bounded Y B)
    (mm : ∀ m ∈ M, (m:ℝ) ≤ P^2) (xx : ∀ x ∈ X, (x:ℝ) ≤ P/Z)
    (yy : ∀ y ∈ Y, (y:ℝ) ≤ P/Z) (unit : ∀ m ∈ M, IsUnit (c m))
    (wn : ∀ m ∈ M, ‖w m‖ ≤ 1) (un : ∀ x ∈ X, ‖u x‖ ≤ 1) (vn : ∀ y ∈ Y, ‖v y‖ ≤ 1) :
    Region f P Z R₀ F B (modes f b N σ r R G c M L X Y w u v) := by
  let T := M.filter fun m => G.Coprime (r*m)
  have sub : T ⊆ M := filter_subset _ _
  have sign : |(σ:ℝ)| = 1 := by rcases hs with rfl|rfl <;> simp
  have h := direct_region f b (N/(R*G)) σ P Z R₀ F B r T L X Y
    (twist σ r G c) (fun m x => w m*u x) (fun _ => v) hb (by positivity) sign rp up budget
    (fun _ e => hm _ (sub e)) hl hx hy (fun _ e => mm _ (sub e)) xx yy
    (fun _ e => twist_unit hs (unit _ (sub e)) (mem_filter.mp e).2)
    (fun m e x ex => by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (wn m (sub e))).trans (un x ex))
    (fun _ _ => vn)
  simp only [sum_product] at h
  convert h using 1
  unfold modes
  symm
  rw [sum_filter]
  apply sum_congr rfl
  intro m em
  have nz := (Nat.mul_pos rp (hm m em).1).ne'
  split
  · rename_i cp
    simp_rw [mode_point f b N σ r R G c w u v m _ _ _ nz cp]
  · rename_i bad
    simp [mode,nz,Nat.coprime_mul_iff_left,bad]
end
end LargeGaps
