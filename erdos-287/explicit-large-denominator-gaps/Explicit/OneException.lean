import Explicit.ZeroRoom
namespace Explicit.Distribution
open Real LargeGaps
noncomputable section
variable {H M : ℕ}

theorem choose_exception (h : 10000 ≤ H) (m : onset H ≤ M)
    (Bad : PrimitiveChar → Prop)
    (single : ∀ x y, Bad x → Bad y → x = y)
    (shape : ∀ x, Bad x → x.χ^2 = 1 ∧ (x.q:ℝ) ≤ exp (4*Z (scale M)) ∧
      p1 x.q ≤ boxWidth (scale M)) :
    ∃ p : ℕ, (p ≠ 1 → p.Prime ∧ H^2 < p) ∧ log p ≤ 4*Z (scale M) ∧
      ∀ x : PrimitiveChar, p.Coprime x.q → ¬ Bad x := by
  by_cases t : ∃ x, Bad x
  · obtain ⟨x,b⟩ := t
    obtain ⟨v,w,z⟩ := shape x b
    let : NeZero x.q := ⟨x.pos.ne'⟩
    have a : ∃ p ∈ x.q.primeFactors, H^2 < p := by
      by_contra! s
      exact z.not_gt (box_excludes_smooth h m x.pos (primitive_smooth x.prim v (by nlinarith) s))
    obtain ⟨p,u,j⟩ := a
    have g := Nat.prime_of_mem_primeFactors u
    have d := Nat.dvd_of_mem_primeFactors u
    refine ⟨p,fun _ => ⟨g,j⟩,?_,?_⟩
    · rw [log_le_iff_le_exp (by exact_mod_cast g.pos)]
      exact (Nat.cast_le.mpr (Nat.le_of_dvd x.pos d)).trans w
    · intro y c e
      rw [single y x e b] at c
      exact g.coprime_iff_not_dvd.mp c d
  · refine ⟨1,fun a => (a rfl).elim,?_,fun x _ e => t ⟨x,e⟩⟩
    rw [Nat.cast_one,log_one]
    have a := log_natCast_nonneg (scale M)
    unfold Z
    positivity
end
end Explicit.Distribution
