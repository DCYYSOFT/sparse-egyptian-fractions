import LargeGaps.Packet
import LargeGaps.Active
namespace LargeGaps
open Finset
noncomputable section
variable {ι α : Type*} [Fintype α] {w : ℕ}

def denom (prime : Bool) (q : ℕ) := if prime then q.totient else q
def selector (prime : Bool) : ℝ := if prime then 1 else 0

theorem cost_exact {v : α → ℕ} (hp : ∀ p, (v p).Prime) (hv : Function.Injective v)
    (f : α → Pick ι) (prime : Bool) :
    ∏ p, cost (v p) (selector prime) (f p) = (denom prime (jointMod v f):ℂ)⁻¹ := by
  rw [cost_product hp]
  cases prime with
  | false => simp [selector,denom,jointMod]
  | true => simp [selector,denom,joint_totient hp hv]

def underlying (S : Finset (Above w)) (p : S) := p.val.val

theorem underlying_prime (S : Finset (Above w)) (p : S) : (underlying S p).Prime :=
  p.val.property.1

theorem underlying_inj (S : Finset (Above w)) : Function.Injective (underlying S) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

variable [Fintype ι] [DecidableEq ι]

def side (v : α → ℕ) (f : α → Pick ι) (b : Bool) :=
  allocated v (fun p => mark b (f p))

def signal (r : ι → ℕ) (x : ι → ℂ) (t : ℝ) := ∏ i, packet (r i) t (x i)

theorem finite_euler (prime : Bool) (x y : ι → ℂ) (t : ℝ) (S : Finset (Above w)) :
    ∏ p ∈ S, raw univ (selector prime) x y t p.val =
      ∑ f : S → Pick ι, (denom prime (jointMod (underlying S) f):ℂ)⁻¹ *
        signal (side (underlying S) f false) x t * signal (side (underlying S) f true) y t := by
  classical
  rw [all_choices]
  apply sum_congr rfl
  intro f _
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (cost_exact (underlying_prime S) (underlying_inj S) f prime)
      (packet_product (underlying_prime S) (underlying_inj S) (fun p => mark false (f p)) x t))
    (packet_product (underlying_prime S) (underlying_inj S) (fun p => mark true (f p)) y t)
end
end LargeGaps
