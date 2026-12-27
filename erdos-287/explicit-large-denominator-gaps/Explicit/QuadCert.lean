import Explicit.Entries
namespace Explicit
def diagInt (zero : Bool) : ℤ := if zero then 1010003 else 51670
def mixInt (zero : Bool) : ℤ := if zero then 3067553 else 9831600

theorem row_bounds : ∀ b : Bool,
    l1Int (row b) ≤ 33000000 ∧ l1Int (rest b) ≤ 43000000 ∧
    row b 1 + row b 3 + row b 4 = mixInt b := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem quad_bounds : ∀ b : Bool, quadInt (rest b) ≤ diagInt b * 10^18 := by
  decide +kernel
end Explicit
