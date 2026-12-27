import Explicit.Agrees
namespace Explicit.Lattice.Rays
open Finset
noncomputable section
variable {m d : ℕ} {f g : ℕ → Stat}
set_option maxRecDepth 8192

def layer (f : ℕ → Stat) (d m : ℕ) := m*ordered d m (restrict m (f m) d)/d.factorial

theorem layer_bound (e : agrees f g) (d : ℕ) :
    ∃ K : ℝ, ∀ m : ℕ, 0 < m → |layer f d m-layer g d m| ≤ K/m := by
  cases d with
  | zero =>
    exact ⟨0,fun m p => by simp [layer,ordered,p.ne']⟩
  | succ d =>
    obtain ⟨B,K,h⟩ := e (d+1)
    refine ⟨(10^70)^(d+1)*|K|,fun m p => ?_⟩
    have a (y : Fin (d+1) → ℕ) :
        |restrict m (f m) (d+1) y-restrict m (g m) (d+1) y| ≤ |K|/m := by
      unfold restrict
      split
      · exact (h m p y).gap.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
      · rw [sub_zero,abs_zero];positivity
    rw [layer,layer,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),mul_div_assoc _ |K|]
    refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (d+1))).trans ?_
    exact rough_norm p (by positivity) d le_rfl _ _ a (fun y t => by simp [restrict,t])

theorem layer_vanish (q : 0 < m) (f : ℕ → Stat) (h : 2*10^70 < d) :
    layer f d m = 0 := by
  have e : ordered d m (restrict m (f m) d) = ordered d m (fun _ => 0*(1:ℝ)) := by
    apply ordered_congr
    intro y _ t
    have a : ¬ good m y := by
      intro b
      have u := many_coords q t univ (fun k _ => (b k).le)
      rw [card_univ,Fintype.card_fin] at u
      have v : 2*(10:ℝ)^70 < d := by exact_mod_cast h
      linarith
    rw [restrict,ite_eq_right a,zero_mul]
  rw [layer,e,ordered_mul,zero_mul,mul_zero,zero_div]

theorem layer_sum (q : 0 < m) (f : ℕ → Stat) :
    m*expect m (restrict m (f m)) = ∑ d ∈ range (2*10^70+1), layer f d m := by
  let n := max m (2*10^70)
  have a : 2*10^70 ≤ n := le_max_right _ _
  have b : m < n+1 := Nat.lt_succ_of_le (le_max_left _ _)
  rw [expect_extend b,mul_sum]
  simp_rw [← mul_div_assoc]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ a))
  intro d _ h
  rw [mem_range] at h
  exact layer_vanish q f (by omega)
end
end Explicit.Lattice.Rays
