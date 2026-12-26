import LargeGaps.Config
namespace LargeGaps
open Finset
open scoped SchwartzMap

theorem config_error (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {P R₀ F : ℝ}, 0 < N → ∀ D : Config N P R₀ F,
      ‖D.actual f - D.main f‖ ≤ ‖D.osc f 1‖ + ‖D.osc f (-1)‖ +
        (⌊P⌋₊:ℝ)^4*(C/(N:ℝ)^29) := by
  obtain ⟨C,hc,h⟩ := count_mode f
  refine ⟨C,hc,?_⟩
  intro N P R₀ F np D
  let g (m d : ℕ) := mainTerm f N D.A D.R m d +
      signedSum f N D.A D.R D.B D.cls 1 m d + signedSum f N D.A D.R D.B D.cls (-1) m d
  have e : ‖D.actual f - D.eval4 g‖ ≤ (⌊P⌋₊:ℝ)^4*(C/(N:ℝ)^29) := by
    refine expand_error (M := D.M) D.u D.v D.s D.t
      (fun m d => apSum f D.A (D.R*m) d D.B (D.n m) N) g
      (B := C/(N:ℝ)^29) (by positivity) D.un D.vn D.sn D.tn ?_
    intro m hm d hd
    exact h N D.A D.R m d np D.ap D.rp (mem_Icc.mp (D.moduli hm)).1 (mem_Icc.mp hd).1
      (D.small hm hd) D.B (D.n m) D.shift D.cls rfl (D.unit m hm)
  have eq : D.eval4 g = D.main f + D.osc f 1 + D.osc f (-1) := by
    unfold Config.eval4 g Config.main Config.osc
    rw [expand_four_add _ _ _ _ _ _ (fun m d => mainTerm f N D.A D.R m d +
      signedSum f N D.A D.R D.B D.cls 1 m d) (signedSum f N D.A D.R D.B D.cls (-1)),
      expand_four_add _ _ _ _ _ _ (mainTerm f N D.A D.R) (signedSum f N D.A D.R D.B D.cls 1)]
    rfl
  have id : D.actual f - D.main f =
      (D.osc f 1 + D.osc f (-1)) + (D.actual f - D.eval4 g) := by rw [eq]; abel
  rw [id]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) e)
end LargeGaps
