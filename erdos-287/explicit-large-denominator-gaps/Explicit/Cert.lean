import Explicit.Phases
namespace Explicit
open Finset ZMod
noncomputable section
set_option maxHeartbeats 3000000 in
theorem cert : ∀ i : Fin 26, i.val ≠ 0 →
    rsum cx (finEquiv 26 i)^2 + rsum cy (finEquiv 26 i)^2 ≤
      (7*((cap i.val:ℤ)*100-750))^2 := by decide +kernel

theorem cap_total : ∑ j : Freq, cap j.val = 564572 := by
  change ∑ j : Fin 26, cap j.val = 564572
  decide +kernel
end
end Explicit
