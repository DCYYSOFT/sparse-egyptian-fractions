import Erdos287.R78Small

-- Reconstructed from batches/881.csv by tools/block.py.
namespace Erdos287.R78.B881
open Erdos287.R9 Erdos287.R77
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def pairs : List Row := [
  (115953758099,127),
  (116870290697,127),
  (117794148749,127),
  (118725157949,127),
  (119663586947,127),
  (120609508961,127),
  (121562767607,127),
  (122523675227,127),
  (123492215459,127),
  (124468417511,127),
  (125452293689,127),
  (126443999687,127),
  (127443527507,127),
  (128450869259,127),
  (129466280267,127),
  (130489617131,127),
  (131521076201,127),
  (132560751881,127),
  (133608590081,127),
  (134664708467,127),
  (135729132509,127),
  (136802041007,127),
  (137883181721,127),
  (138973141841,127),
  (140071645499,127),
  (141178822121,127),
  (142294810001,127),
  (143419458167,127),
  (144553186139,127),
  (145695863741,127),
  (146847579209,127),
  (148008420041,127),
  (149178296951,127),
  (150357559109,127),
  (151546132019,127),
  (152743946549,127),
  (153951281261,127),
  (155168279999,127),
  (156394839119,127),
  (157631149271,127),
  (158877095339,127),
  (160133032187,127),
  (161398845299,127),
  (162674703461,127),
  (163960600169,127),
  (165256715999,127),
  (166563024101,127),
  (167879680427,127),
  (169206784277,127),
  (170544325181,127),
  (171892469267,127),
  (173251282187,127),
  (174620738777,127),
  (176001028349,127),
  (177392314997,127),
  (178794608969,127),
  (180207926099,127),
  (181632469127,127),
  (183068244881,127),
  (184515318857,127),
  (185973899927,127),
  (187443984389,127),
  (188925685439,127),
  (190419021251,127)]

def prior : Row := (115044326249,127)
def finalPair : Row := (190419021251,127)

theorem count : pairs.length = 64 := by decide +kernel

private theorem done_64 : Certified (pairs.drop 64) := by
  intro r hr
  rw [List.drop_eq_nil_of_le count.le] at hr
  contradiction

private def certs_54 : List Cert := [
  .node 177392314997 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 3411390673 5 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 283 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 863 5 [(1, .two), (1, .node 431 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 178794608969 3 [(3, .two), (1, .node 22349326121 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 2549 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 19927 6 [(1, .two), (5, .node 3 2 [(1, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 180207926099 2 [(1, .two), (1, .node 90103963049 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 8062273 5 [(6, .two), (2, .node 3 2 [(1, .two)]), (1, .node 13997 2 [(2, .two), (1, .node 3499 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 181632469127 5 [(1, .two), (1, .node 90816234563 2 [(1, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 631 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1944923 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 138923 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 9923 2 [(1, .two), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 183068244881 6 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 239 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])]), (1, .node 2017 5 [(5, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 184515318857 5 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 284153 5 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 3229 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 269 2 [(2, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 185973899927 5 [(1, .two), (1, .node 105269 2 [(2, .two), (1, .node 26317 6 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 883327 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 147221 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 433 5 [(4, .two), (3, .node 3 2 [(1, .two)])])])])],
  .node 187443984389 2 [(2, .two), (1, .node 39103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (3, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 1198399 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 379 2 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 188925685439 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 793805401 17 [(3, .two), (3, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])])],
  .node 190419021251 2 [(1, .two), (4, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 8017643 2 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 235813 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 457 13 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])]]

private theorem done_54 : Certified (pairs.drop 54) :=
  small_block pairs 54 10 certs_54 done_64 (by decide +kernel) (by decide +kernel)

private def certs_44 : List Cert := [
  .node 163960600169 3 [(3, .two), (2, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1601 3 [(6, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 35461 6 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 165256715999 7 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 441862877 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1213909 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 101159 7 [(1, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1367 5 [(1, .two), (1, .node 683 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 166563024101 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3521417 3 [(3, .two), (1, .node 440177 3 [(4, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 167879680427 2 [(1, .two), (2, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 3187 2 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 72959 17 [(1, .two), (1, .node 36479 7 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 169206784277 2 [(2, .two), (1, .node 461 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 91760729 3 [(3, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 603689 3 [(3, .two), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 1279 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 170544325181 3 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1999 3 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 185467 7 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 30911 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 171892469267 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 3533 2 [(2, .two), (1, .node 883 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 3475243 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 277 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 173251282187 2 [(1, .two), (1, .node 30011 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 3001 14 [(3, .two), (1, .node 3 2 [(1, .two)]), (3, .node 5 2 [(2, .two)])])]), (1, .node 2886463 5 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 53453 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 174620738777 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 6421 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 309037 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 283 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 176001028349 2 [(2, .two), (1, .node 59951 11 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])])]), (1, .node 733937 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 6553 10 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])]]

private theorem done_44 : Certified (pairs.drop 44) :=
  small_block pairs 44 10 certs_44 done_54 (by decide +kernel) (by decide +kernel)

private def certs_34 : List Cert := [
  .node 151546132019 2 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 56891 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 5689 11 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 78347 2 [(1, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 911 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 152743946549 2 [(2, .two), (1, .node 347 2 [(1, .two), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 6173 2 [(2, .two), (1, .node 1543 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 257 3 [(8, .two)])])]), (1, .node 17827 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2971 10 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 153951281261 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])]), (1, .node 367 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])]), (1, .node 21871 6 [(1, .two), (7, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])],
  .node 155168279999 13 [(1, .two), (1, .node 1009 11 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 76892111 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7689211 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 256307 2 [(1, .two), (1, .node 128153 3 [(3, .two), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 156394839119 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 587950523 2 [(1, .two), (1, .node 1301 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 225961 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 269 2 [(2, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 157631149271 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 229 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 311 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])]), (1, .node 4517 2 [(2, .two), (1, .node 1129 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 158877095339 2 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 49157 2 [(2, .two), (1, .node 12289 11 [(12, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 124309 2 [(2, .two), (3, .node 3 2 [(1, .two)]), (1, .node 1151 17 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 160133032187 2 [(1, .two), (1, .node 80066516093 2 [(2, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2237 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 308551 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 17 3 [(4, .two)])])])],
  .node 161398845299 2 [(1, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 9923 2 [(1, .two), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 219799 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 12211 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 162674703461 3 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 347 2 [(1, .two), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 23440159 3 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 62011 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_34 : Certified (pairs.drop 34) :=
  small_block pairs 34 10 certs_34 done_44 (by decide +kernel) (by decide +kernel)

private def certs_24 : List Cert := [
  .node 140071645499 2 [(1, .two), (1, .node 701 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 99908449 17 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 10729 7 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 141178822121 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 81839 7 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 142294810001 6 [(4, .two), (4, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2032783 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 7879 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])])])],
  .node 143419458167 5 [(1, .two), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 1215419137 5 [(8, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1582577 3 [(4, .two), (1, .node 98911 12 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 144553186139 2 [(1, .two), (1, .node 72276593069 2 [(2, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 247522579 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 463 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 89101 2 [(2, .two), (4, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 145695863741 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1040684741 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 52034237 2 [(2, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 23609 6 [(3, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 227 2 [(1, .two), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 146847579209 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 40847 5 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1571 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 40853 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1459 3 [(1, .two), (6, .node 3 2 [(1, .two)])])])],
  .node 148008420041 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 140837 2 [(2, .two), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])]), (1, .node 257 3 [(8, .two)])])],
  .node 149178296951 13 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 5507 2 [(1, .two), (1, .node 2753 3 [(6, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 541777 5 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11287 3 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 150357559109 2 [(2, .two), (1, .node 65731 10 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 313 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 571867 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 95311 3 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 353 3 [(5, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])]]

private theorem done_24 : Certified (pairs.drop 24) :=
  small_block pairs 24 10 certs_24 done_34 (by decide +kernel) (by decide +kernel)

private def certs_14 : List Cert := [
  .node 129466280267 2 [(1, .two), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 487 3 [(1, .two), (5, .node 3 2 [(1, .two)])]), (1, .node 1601473 17 [(6, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 439 15 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 130489617131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 449964197 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 10226459 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 4513 7 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 131521076201 3 [(3, .two), (2, .node 5 2 [(2, .two)]), (1, .node 3167 5 [(1, .two), (1, .node 1583 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 207643 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 34607 10 [(1, .two), (3, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 132560751881 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 54328177 5 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 53897 3 [(3, .two), (1, .node 6737 3 [(4, .two), (1, .node 421 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 133608590081 3 [(8, .two), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2130239 11 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 2617 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])])])])],
  .node 134664708467 2 [(1, .two), (1, .node 67332354233 5 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 769 11 [(8, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 76537 5 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 1063 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 135729132509 2 [(2, .two), (1, .node 33932283127 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 1120543 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 186757 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 136802041007 5 [(1, .two), (1, .node 1097 3 [(3, .two), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])]), (1, .node 4639 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 773 2 [(2, .two), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 13441 11 [(7, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 137883181721 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 389 2 [(2, .two), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 150193 5 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 138973141841 3 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2437 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 54833 3 [(4, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])]]

private theorem done_14 : Certified (pairs.drop 14) :=
  small_block pairs 14 10 certs_14 done_24 (by decide +kernel) (by decide +kernel)

private def certs_4 : List Cert := [
  .node 119663586947 2 [(1, .two), (1, .node 59831793473 3 [(6, .two), (4, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 63853 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 313 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 120609508961 3 [(5, .two), (1, .node 5 2 [(2, .two)]), (1, .node 753809431 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 207661 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 3461 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 121562767607 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 377524123 7 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 62920687 7 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])])])])],
  .node 122523675227 2 [(1, .two), (1, .node 257 3 [(8, .two)]), (1, .node 1747 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 136447 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 22741 7 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 379 2 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 123492215459 2 [(1, .two), (1, .node 61746107729 3 [(4, .two), (2, .node 17 3 [(4, .two)]), (1, .node 13353397 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2239 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 373 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 124468417511 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 2551 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 4879201 7 [(5, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 125452293689 3 [(3, .two), (1, .node 28597 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2383 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 397 5 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 548363 2 [(1, .two), (1, .node 487 3 [(1, .two), (5, .node 3 2 [(1, .two)])]), (1, .node 563 2 [(1, .two), (1, .node 281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 126443999687 5 [(1, .two), (1, .node 250403 2 [(1, .two), (1, .node 125201 3 [(4, .two), (2, .node 5 2 [(2, .two)]), (1, .node 313 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 252481 7 [(6, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 263 5 [(1, .two), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 127443527507 2 [(1, .two), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 355987507 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 809 3 [(3, .two), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])]), (1, .node 10477 2 [(2, .two), (3, .node 3 2 [(1, .two)]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 128450869259 2 [(1, .two), (1, .node 971 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 66143599 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 5323 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 887 5 [(1, .two), (1, .node 443 2 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])])])])])]]

private theorem done_4 : Certified (pairs.drop 4) :=
  small_block pairs 4 10 certs_4 done_14 (by decide +kernel) (by decide +kernel)

private def certs_0 : List Cert := [
  .node 115953758099 2 [(1, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 10289 3 [(4, .two), (1, .node 643 11 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])]), (1, .node 152293 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (3, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 116870290697 3 [(3, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 521 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 966893 2 [(2, .two), (1, .node 17 3 [(4, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 241 7 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 117794148749 2 [(2, .two), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 8583077 2 [(2, .two), (1, .node 2145769 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3083 2 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 118725157949 2 [(2, .two), (1, .node 659 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 1319 13 [(1, .two), (1, .node 659 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])]), (1, .node 34147 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])]]

private theorem done_0 : Certified (pairs.drop 0) :=
  small_block pairs 0 4 certs_0 done_4 (by decide +kernel) (by decide +kernel)

theorem primes : Certified pairs := by
  simpa only [List.drop_zero] using done_0

#print axioms primes
end Erdos287.R78.B881
