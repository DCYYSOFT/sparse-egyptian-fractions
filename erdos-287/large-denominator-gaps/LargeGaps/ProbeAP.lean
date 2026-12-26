import LargeGaps.OrthogonalAP
namespace LargeGaps
open Finset
open scoped Classical ComplexConjugate SchwartzMap
noncomputable section
variable {ψ : 𝓢(ℝ,ℂ)} {N q X a : ℕ}

def primeKernel (ψ : 𝓢(ℝ,ℂ)) (N n : ℕ) :=
  kernelAt ψ N n * (((Real.log n)^2 : ℝ):ℂ)

def primeMass (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) :=
  ∑ n ∈ Ioc 0 X with n.Prime, primeKernel ψ N n

def probeAP (ψ : 𝓢(ℝ,ℂ)) (N X q a : ℕ) :=
  ∑ n ∈ Ioc 0 X with n.Prime, if n ≡ a [MOD q] then primeKernel ψ N n else 0

theorem probe_ap (w : WindowRange ψ N X) (p : 0 < q) (h : q^200 ≤ X) (ha : a.Coprime q) :
    (q.totient:ℂ)*probeAP ψ N X q a = primeMass ψ N X +
      ∑ x ∈ charList X, if x.q ∣ q then conj (x.val a) * primeProbe ψ N X x else 0 := by
  have : NeZero q := ⟨p.ne'⟩
  let S := (Ioc 0 X).filter Nat.Prime
  have t (x : PrimitiveChar) : (if x.q ∣ q then conj (x.val a)*primeProbe ψ N X x else 0) =
      ∑ n ∈ S, primeKernel ψ N n * (if x.q ∣ q then conj (x.val a)*x.val n else 0) := by
    by_cases d : x.q ∣ q
    · simp only [d,ite_true,primeProbe,mul_sum]
      apply sum_congr rfl
      intro n _
      unfold primeKernel
      ring
    · simp [d]
  simp_rw [t]
  rw [sum_comm (s := charList X),probeAP,mul_sum,primeMass,← sum_add_distrib]
  apply sum_congr rfl
  intro n m
  have pr := (mem_filter.mp m).2
  rw [← mul_sum]
  by_cases l : n ≤ q
  · have z := w.low n ((Nat.pow_le_pow_left l 2).trans
      ((Nat.pow_le_pow_right p (by decide : 2 ≤ 200)).trans h)) pr.pos
    simp [primeKernel,z]
  have c := pr.coprime_iff_not_dvd.mpr (fun d => l (Nat.le_of_dvd p d))
  rw [← show ∀ y : ℂ, primeKernel ψ N n * (1+y) = primeKernel ψ N n + primeKernel ψ N n * y from fun y => by ring,← orthogonal_ap h ha c]
  split_ifs <;> ring
end
end LargeGaps
