import Extended
namespace Erdos287.R78.Check64
open Erdos287.R9 Erdos287.R77
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192
def pairs : List Row := [(18385829683280125817,127),(18531169666926452369,127)]
def cs : List Cert := [.node 18385829683280125817 3 [(3, .two), (1, .node 17 3 [(4, .two)]), (1, .node 3805471 6 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 42283 2 [(1, .two), (6, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 35525148961 19 [(5, .two), (1, .node 3 2 [(1, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 5 2 [(2, .two)]), (1, .node 1510423 13 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 251737 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 617 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],.node 18531169666926452369 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 21587 2 [(1, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])])]), (1, .node 7664653357397 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 42131 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 5 2 [(2, .two)]), (1, .node 383 5 [(1, .two), (1, .node 191 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])]), (1, .node 341963 2 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 8999 7 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 409 21 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])])]]
theorem primes : Certified pairs := by
  have tail : Certified (pairs.drop 2) := by
    intro r hr
    simp [pairs] at hr
  simpa only [List.drop_zero] using small_block pairs 0 2 cs tail (by decide +kernel) (by decide +kernel)
theorem crossing : 18385829683280125817 < (2:ℕ)^64 ∧ (2:ℕ)^64 < 18531169666926452369 ∧
    threshold (18531169666926452369,127) < lowerEnd (18385829683280125817,127) := by decide +kernel
#print axioms primes
#print axioms crossing
end Erdos287.R78.Check64
