import Erdos287.R78Small

-- Reconstructed from batches/817.csv by tools/block.py.
namespace Erdos287.R78.B817
open Erdos287.R9 Erdos287.R77
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def pairs : List Row := [
  (70056329411,127),
  (70609882817,127),
  (71168030501,127),
  (71730474671,127),
  (72297492437,127),
  (72868996097,127),
  (73444896737,127),
  (74025461687,127),
  (74610595337,127),
  (75200373539,127),
  (75794813561,127),
  (76393910657,127),
  (76997725139,127),
  (77606381519,127),
  (78219800537,127),
  (78838122959,127),
  (79461330797,127),
  (80089405079,127),
  (80722517411,127),
  (81360551057,127),
  (82003677491,127),
  (82651861037,127),
  (83305207757,127),
  (83963695877,127),
  (84627422027,127),
  (85296387101,127),
  (85970640779,127),
  (86650193639,127),
  (87335063867,127),
  (88025422547,127),
  (88721223917,127),
  (89422563701,127),
  (90129365639,127),
  (90841808201,127),
  (91559910419,127),
  (92283616109,127),
  (93013011431,127),
  (93748084169,127),
  (94489128329,127),
  (95236029971,127),
  (95988870539,127),
  (96747544259,127),
  (97512264497,127),
  (98283021611,127),
  (99059800517,127),
  (99842661749,127),
  (100631884187,127),
  (101427261191,127),
  (102229040909,127),
  (103037016737,127),
  (103851360677,127),
  (104672314997,127),
  (105499741247,127),
  (106333696247,127),
  (107174158901,127),
  (108021203819,127),
  (108875047091,127),
  (109735707479,127),
  (110603145827,127),
  (111477453917,127),
  (112358690627,127),
  (113246894021,127),
  (114142027169,127),
  (115044326249,127)]

def prior : Row := (69507007061,127)
def finalPair : Row := (115044326249,127)

theorem count : pairs.length = 64 := by decide +kernel

private theorem done_64 : Certified (pairs.drop 64) := by
  intro r hr
  rw [List.drop_eq_nil_of_le count.le] at hr
  contradiction

private def certs_54 : List Cert := [
  .node 107174158901 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3329 3 [(8, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 7487 5 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 108021203819 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 227 2 [(1, .two), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 21630197 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 5897 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 108875047091 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 10887504709 10 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 176413 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 241 7 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 109735707479 13 [(1, .two), (1, .node 1109 2 [(2, .two), (1, .node 277 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 4229 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])])]), (1, .node 11699 2 [(1, .two), (1, .node 5849 3 [(3, .two), (1, .node 17 3 [(4, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 110603145827 2 [(1, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 15494977 5 [(6, .two), (4, .node 3 2 [(1, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 111477453917 2 [(2, .two), (1, .node 27869363479 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 12795851 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 255917 2 [(2, .two), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])]), (1, .node 467 2 [(1, .two), (1, .node 233 3 [(3, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])])],
  .node 112358690627 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 26841541 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 607 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])])])],
  .node 113246894021 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 397 5 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1097141 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 4987 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 277 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 114142027169 3 [(5, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 274379873 3 [(5, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 16087 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 383 5 [(1, .two), (1, .node 191 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])])],
  .node 115044326249 3 [(3, .two), (1, .node 499 7 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 641 3 [(7, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 44959 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]]

private theorem done_54 : Certified (pairs.drop 54) :=
  small_block pairs 54 10 certs_54 done_64 (by decide +kernel) (by decide +kernel)

private def certs_44 : List Cert := [
  .node 99059800517 2 [(2, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 13096219 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2182703 5 [(1, .two), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 17891 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1789 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])])])])],
  .node 99842661749 2 [(2, .two), (1, .node 24960665437 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 203947 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1789 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])])])],
  .node 100631884187 2 [(1, .two), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 185667683 2 [(1, .two), (1, .node 92833841 3 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 101427261191 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 10142726119 7 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 241493479 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2287 19 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 17599 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 419 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])])],
  .node 102229040909 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 594354889 17 [(3, .two), (3, .node 3 2 [(1, .two)]), (1, .node 1321 13 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 2083 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 347 2 [(1, .two), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 103037016737 3 [(5, .two), (1, .node 3219906773 2 [(2, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 619 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])]), (1, .node 44843 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 3203 2 [(1, .two), (1, .node 1601 3 [(6, .two), (2, .node 5 2 [(2, .two)])])])])])],
  .node 103851360677 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1885601 15 [(5, .two), (2, .node 5 2 [(2, .two)]), (1, .node 2357 2 [(2, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 104672314997 2 [(2, .two), (1, .node 617 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 4871 11 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 487 3 [(1, .two), (5, .node 3 2 [(1, .two)])])]), (1, .node 8707 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1451 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 105499741247 5 [(1, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 3677 2 [(2, .two), (1, .node 919 7 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])]), (1, .node 387727 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 64621 6 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 359 7 [(1, .two), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 106333696247 5 [(1, .two), (1, .node 63149 2 [(2, .two), (1, .node 15787 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 877 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])]), (1, .node 841927 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 140321 6 [(5, .two), (1, .node 5 2 [(2, .two)]), (1, .node 877 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])])]]

private theorem done_44 : Certified (pairs.drop 44) :=
  small_block pairs 44 10 certs_44 done_54 (by decide +kernel) (by decide +kernel)

private def certs_34 : List Cert := [
  .node 91559910419 2 [(1, .two), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])]), (1, .node 5478037 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 456503 5 [(1, .two), (1, .node 228251 2 [(1, .two), (3, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 92283616109 2 [(2, .two), (1, .node 23070904027 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 3845150671 12 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 2221 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 57709 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 229 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])])],
  .node 93013011431 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1873 10 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 4965991 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 165533 2 [(2, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1427 2 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])],
  .node 93748084169 3 [(3, .two), (1, .node 8597 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 307 5 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])]), (1, .node 1363093 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 113591 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 307 5 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])],
  .node 94489128329 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1687305863 10 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 223 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 20231 29 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (2, .node 17 3 [(4, .two)])])])],
  .node 95236029971 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 257 3 [(8, .two)]), (1, .node 2441 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 95988870539 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 353 3 [(5, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 443 2 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])]), (1, .node 27901 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 96747544259 2 [(1, .two), (1, .node 48373772129 3 [(5, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 137425489 7 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2863031 13 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 6983 5 [(1, .two), (1, .node 3491 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 349 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])])])],
  .node 97512264497 3 [(4, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2319953 3 [(4, .two), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 2377 5 [(3, .two), (3, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 98283021611 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 138426791 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 2447 5 [(1, .two), (1, .node 1223 5 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])]), (1, .node 5657 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])])])]]

private theorem done_34 : Certified (pairs.drop 34) :=
  small_block pairs 34 10 certs_34 done_44 (by decide +kernel) (by decide +kernel)

private def certs_24 : List Cert := [
  .node 84627422027 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 785347 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (2, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 85296387101 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 2069 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 2383 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 397 5 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 85970640779 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 6607 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 367 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])]), (1, .node 591457 5 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])])],
  .node 86650193639 7 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 2548535107 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1361 3 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 24007 17 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 4001 3 [(5, .two), (3, .node 5 2 [(2, .two)])])])])],
  .node 87335063867 2 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])]), (1, .node 18749477 2 [(2, .two), (1, .node 4687369 13 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 27901 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])],
  .node 88025422547 2 [(1, .two), (1, .node 3433 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 12820481 3 [(13, .two), (1, .node 5 2 [(2, .two)]), (1, .node 313 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 88721223917 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 293 2 [(2, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 5823131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3709 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])],
  .node 89422563701 3 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 9218821 11 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 223 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 90129365639 11 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])]), (1, .node 13810813 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 313 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3677 2 [(2, .two), (1, .node 919 7 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])],
  .node 90841808201 3 [(3, .two), (2, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 167173 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13931 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])]]

private theorem done_24 : Certified (pairs.drop 24) :=
  small_block pairs 24 10 certs_24 done_34 (by decide +kernel) (by decide +kernel)

private def certs_14 : List Cert := [
  .node 78219800537 3 [(3, .two), (1, .node 431 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 22685557 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])]), (1, .node 13799 7 [(1, .two), (1, .node 6899 2 [(1, .two), (1, .node 3449 3 [(3, .two), (1, .node 431 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])])],
  .node 78838122959 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 163 2 [(1, .two), (4, .node 3 2 [(1, .two)])]), (1, .node 486589 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 79461330797 2 [(2, .two), (1, .node 105037 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 8753 3 [(4, .two), (1, .node 547 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 189127 5 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 80089405079 13 [(1, .two), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1669 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 120569 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2153 3 [(3, .two), (1, .node 269 2 [(2, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 80722517411 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 350967467 2 [(1, .two), (1, .node 191 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 918763 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11779 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])])])])])],
  .node 81360551057 3 [(4, .two), (1, .node 17 3 [(4, .two)]), (1, .node 14869 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 20117 2 [(2, .two), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 82003677491 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13001 3 [(3, .two), (3, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 90107 2 [(1, .two), (1, .node 45053 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1609 7 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 82651861037 2 [(2, .two), (1, .node 20662965259 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 264909811 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 47221 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 787 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 83305207757 2 [(2, .two), (1, .node 39023 5 [(1, .two), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 533693 2 [(2, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 5801 3 [(3, .two), (2, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 83963695877 2 [(2, .two), (1, .node 1151 17 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 18237119 17 [(1, .two), (1, .node 9118559 7 [(1, .two), (1, .node 4559279 7 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 119981 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 857 3 [(3, .two), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])])])])]]

private theorem done_14 : Certified (pairs.drop 14) :=
  small_block pairs 14 10 certs_14 done_24 (by decide +kernel) (by decide +kernel)

private def certs_4 : List Cert := [
  .node 72297492437 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1033 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 1345921 13 [(7, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 701 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 72868996097 3 [(10, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 65951 13 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 1319 13 [(1, .two), (1, .node 659 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 73444896737 3 [(5, .two), (1, .node 2295153023 5 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 528107 2 [(1, .two), (1, .node 264053 2 [(2, .two), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])]), (1, .node 263 5 [(1, .two), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 74025461687 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 3364793713 5 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 3338089 7 [(3, .two), (1, .node 3 2 [(1, .two)]), (2, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 823 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])])])])],
  .node 74610595337 3 [(3, .two), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 3847 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 641 3 [(7, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 23537 3 [(4, .two), (1, .node 1471 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 75200373539 2 [(1, .two), (1, .node 223 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 168610703 5 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3307 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 75794813561 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1894870339 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 315811723 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 465799 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2677 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 223 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])])])])],
  .node 76393910657 3 [(7, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 599 7 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 3847 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 641 3 [(7, .two), (1, .node 5 2 [(2, .two)])])])],
  .node 76997725139 2 [(1, .two), (1, .node 38498862569 3 [(3, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 5483 2 [(1, .two), (1, .node 2741 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])])]), (1, .node 21407 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 77606381519 7 [(1, .two), (2, .node 641 3 [(7, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 94439 7 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 2053 2 [(2, .two), (3, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])]]

private theorem done_4 : Certified (pairs.drop 4) :=
  small_block pairs 4 10 certs_4 done_14 (by decide +kernel) (by decide +kernel)

private def certs_0 : List Cert := [
  .node 70056329411 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7005632941 6 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 8537 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 70609882817 5 [(6, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1496987 5 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 44029 6 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 1223 5 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 71168030501 2 [(2, .two), (3, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1549 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 13127 5 [(1, .two), (1, .node 6563 5 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 71730474671 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 311871629 2 [(2, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 821 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 4129 13 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_0 : Certified (pairs.drop 0) :=
  small_block pairs 0 4 certs_0 done_4 (by decide +kernel) (by decide +kernel)

theorem primes : Certified pairs := by
  simpa only [List.drop_zero] using done_0

#print axioms primes
end Erdos287.R78.B817
