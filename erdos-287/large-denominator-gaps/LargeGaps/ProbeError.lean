import LargeGaps.ProbeBudget
namespace LargeGaps.Lines.Screen
open Finset Filter
open scoped SchwartzMap
noncomputable section
variable {ι κ α : Type*} [Fintype κ] [DecidableEq κ] {w c D : ℕ} {L : Lines ι}
    {ψ : 𝓢(ℝ,ℂ)} (sc : L.Screen w c) (e : κ ↪ ι) {s ε : ℝ}

include sc in
theorem probe_error (p : 0 < D) (v : ∀ᶠ N : ℕ in atTop, WindowRange ψ N (D*N))
    (i : ι) (out : ∀ j, i ≠ e j) (hw : 12 * Fintype.card κ ≤ w)
    (U : Finset α) (f : α → κ → SmoothLine) (hs : s ≤ 1/1000) (h : narrow (tensorSum U f) s)
    (ep : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ‖(L.A i:ℂ)*(modulus w).totient *
        (L.restrictTo e).probeSquare w c (L.A i) (L.B i) (tensorSum U f) ψ N (D*N) -
        (signedMean true (cutoff w (N^2)) (tensorSum U f) (Real.log N)⁻¹:ℂ)*primeMass ψ N (D*N)‖ *
        Real.log N ^ Fintype.card κ ≤ ε*(N*Real.log N) := by
  have sm : s ≤ 2 := by linarith
  obtain ⟨K,k,t⟩ := (sc.restrictTo e).phase_estimate hw (L.pos i) (sc.small i) (L.B i) U f sm h
  filter_upwards [v,t,probe_budget ψ p v (phase_ge (ι := κ)) k ep (Fintype.card κ),
    probe_size (w := w) (L.A i*modulus w) hs h,eventually_gt_atTop 1,
    eventually_ge_atTop (L.B i ^ 2)] with N r a b z n m
  rw [sc.probe_identity e r i out n (m.trans r.le) sm h (fun j u => (z j u).trans r.le)]
  exact b _ a
end
end LargeGaps.Lines.Screen
