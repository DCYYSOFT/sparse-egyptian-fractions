import Explicit.FourTest
namespace Explicit.Lattice.Rays
open Finset
noncomputable section
def forward (k : ℕ) (x : SeqR) : SeqR := fun i => x (k+i)
def translate (v : Point) (f : Test) : Test := fun x y z w =>
  f (forward v.1.toNat x) (forward v.2.1.toNat y)
    (forward v.2.2.1.toNat z) (forward v.2.2.2.toNat w)
def weight (v : Point) (x y z w : ℝ) :=
  x^v.1.toNat*y^v.2.1.toNat*z^v.2.2.1.toNat*w^v.2.2.2.toNat

theorem forward_sample {F : SeqR → ℝ} (h : Sampled F) (k : ℕ) :
    Sampled (fun x => F (forward k x)) := by
  obtain ⟨S,c,e⟩ := h
  simp_rw [e]
  exact Sampled.sum S (fun i x => c i*x (k+i)) (fun _ _ => (Sampled.coord _).scale _)

theorem forward_exp {F : SeqR → ℝ} (h : Sampled F) (k : ℕ) (x : ℝ) :
    F (forward k (exponential x)) = x^k*F (exponential x) := by
  obtain ⟨S,c,e⟩ := h
  rw [e,e,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [forward,exponential,pow_add]
  ring

variable {f : Test}
theorem Multi.translate (h : Multi f) (v : Point) : Multi (Rays.translate v f) :=
  ⟨fun _ _ _ => forward_sample (h.1 _ _ _) _,
   fun _ _ _ => forward_sample (h.2.1 _ _ _) _,
   fun _ _ _ => forward_sample (h.2.2.1 _ _ _) _,
   fun _ _ _ => forward_sample (h.2.2.2 _ _ _) _⟩

theorem probe_translate (h : Multi f) (v : Point) (x y z w : ℝ) :
    probe (translate v f) x y z w = weight v x y z w*probe f x y z w := by
  unfold probe translate weight
  rw [forward_exp (h.1 _ _ _),forward_exp (h.2.1 _ _ _),
    forward_exp (h.2.2.1 _ _ _),forward_exp (h.2.2.2 _ _ _)]
  ring
end
end Explicit.Lattice.Rays
