import Erdos287.R78Fast

-- Reconstructed from batches/225.csv by tools/block.py.
namespace Erdos287.R78.B225
open Erdos287.R9 Erdos287.R77
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def pairs : List Row := [
  (667636577,127),
  (672912059,127),
  (678165797,127),
  (683520527,127),
  (688917329,127),
  (694358369,127),
  (699842879,127),
  (705373241,127),
  (710942699,127),
  (716548799,127),
  (722168021,127),
  (727839971,127),
  (733545797,127),
  (739317311,127),
  (745158101,127),
  (750992069,127),
  (756819197,127),
  (762795881,127),
  (768723107,127),
  (774753569,127),
  (780865601,127),
  (787036721,127),
  (793186259,127),
  (799450187,127),
  (805727339,127),
  (812083817,127),
  (818465429,127),
  (824797601,127),
  (831257327,127),
  (837703109,127),
  (844311599,127),
  (850970639,127),
  (857690699,127),
  (864421541,127),
  (871239179,127),
  (877976399,127),
  (884901239,127),
  (891793541,127),
  (898821881,127),
  (905904899,127),
  (912969569,127),
  (920161787,127),
  (927401351,127),
  (934692221,127),
  (942053201,127),
  (949461857,127),
  (956939099,127),
  (964484837,127),
  (972079877,127),
  (979710101,127),
  (987413807,127),
  (995200589,127),
  (1003062059,127),
  (1010920847,127),
  (1018863137,127),
  (1026916139,127),
  (1035012371,127),
  (1043111441,127),
  (1051335821,127),
  (1059580517,127),
  (1067872121,127),
  (1076250557,127),
  (1084754159,127),
  (1093309907,127),
  (1101949151,127),
  (1110637211,127),
  (1119359999,127),
  (1128199871,127),
  (1137117581,127),
  (1146076007,127),
  (1155019469,127),
  (1164129749,127),
  (1173317927,127),
  (1182482201,127),
  (1191829601,127),
  (1201195889,127),
  (1210677119,127),
  (1220231807,127),
  (1229846207,127),
  (1239547091,127)]

def prior : Row := (662486171,127)
def finalPair : Row := (1239547091,127)

theorem count : pairs.length = 80 := by decide +kernel

private theorem done_80 : Certified (pairs.drop 80) := by
  intro r hr
  rw [List.drop_eq_nil_of_le count.le] at hr
  contradiction

private def certs_70 : List Cert := [
  .node 1155019469 2 [(2, .two), (1, .node 887 5 [(1, .two), (1, .node 443 2 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])])]), (1, .node 325541 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 397 5 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 1164129749 2 [(2, .two), (1, .node 291032437 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 229 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 105907 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 929 3 [(5, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 1173317927 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 6221 3 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 311 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])]), (1, .node 8573 2 [(2, .two), (1, .node 2143 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])])])],
  .node 1182482201 3 [(3, .two), (2, .node 5 2 [(2, .two)]), (1, .node 389 2 [(2, .two), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 15199 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 1191829601 3 [(5, .two), (2, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 114599 7 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 5209 17 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 1201195889 3 [(4, .two), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 728881 11 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 3037 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 1210677119 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 86476937 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 118787 2 [(1, .two), (1, .node 59393 5 [(11, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 1220231807 5 [(1, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 16489619 2 [(1, .two), (1, .node 1459 3 [(1, .two), (6, .node 3 2 [(1, .two)])]), (1, .node 5651 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 1229846207 5 [(1, .two), (1, .node 277 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 2219939 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 158567 5 [(1, .two), (1, .node 79283 2 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 809 3 [(3, .two), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])])])])])],
  .node 1239547091 10 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 3998539 2 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 74047 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_70 : Certified (pairs.drop 70) :=
  fast_block pairs 70 10 certs_70 done_80 (by decide +kernel) (by decide +kernel)

private def certs_60 : List Cert := [
  .node 1067872121 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 337 10 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 11317 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])],
  .node 1076250557 2 [(2, .two), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 5724737 3 [(6, .two), (1, .node 89449 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 3727 3 [(1, .two), (4, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 1084754159 11 [(1, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 557 2 [(2, .two), (1, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 13339 2 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 1093309907 2 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 42050381 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 2102519 11 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 95569 14 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 181 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])],
  .node 1101949151 17 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 2221 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 9923 2 [(1, .two), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])],
  .node 1110637211 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 5845459 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 617 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1579 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 263 5 [(1, .two), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 1119359999 14 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 4909 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 409 21 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])]), (1, .node 4957 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 1128199871 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 7417 5 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])],
  .node 1137117581 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])]), (1, .node 376529 3 [(4, .two), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 233 3 [(3, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 1146076007 5 [(1, .two), (1, .node 573038003 2 [(1, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 811 3 [(1, .two), (4, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 5273 3 [(3, .two), (1, .node 659 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])]]

private theorem done_60 : Certified (pairs.drop 60) :=
  fast_block pairs 60 10 certs_60 done_70 (by decide +kernel) (by decide +kernel)

private def certs_50 : List Cert := [
  .node 987413807 5 [(1, .two), (1, .node 373 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])]), (1, .node 1323611 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 132361 7 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 1103 5 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 995200589 2 [(2, .two), (1, .node 2963 2 [(1, .two), (1, .node 1481 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 83969 3 [(11, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])],
  .node 1003062059 2 [(1, .two), (1, .node 4349 2 [(2, .two), (1, .node 1087 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 181 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])]), (1, .node 115321 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (2, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 1010920847 5 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 948331 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 257 3 [(8, .two)])])],
  .node 1018863137 3 [(5, .two), (1, .node 229 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 257 3 [(8, .two)]), (1, .node 541 2 [(2, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])],
  .node 1026916139 2 [(1, .two), (1, .node 513458069 2 [(2, .two), (1, .node 128364517 6 [(2, .two), (2, .node 3 2 [(1, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1373 2 [(2, .two), (3, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 1035012371 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 647 5 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 22853 2 [(2, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 1043111441 6 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 64231 12 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 2141 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 1051335821 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 52566791 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 5256679 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 257 3 [(8, .two)]), (1, .node 487 3 [(1, .two), (5, .node 3 2 [(1, .two)])])])])],
  .node 1059580517 2 [(2, .two), (1, .node 181 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 1463509 2 [(2, .two), (4, .node 3 2 [(1, .two)]), (1, .node 4517 2 [(2, .two), (1, .node 1129 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])]]

private theorem done_50 : Certified (pairs.drop 50) :=
  fast_block pairs 50 10 certs_50 done_60 (by decide +kernel) (by decide +kernel)

private def certs_40 : List Cert := [
  .node 912969569 3 [(5, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 582251 2 [(1, .two), (3, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])])],
  .node 920161787 2 [(1, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 6866879 13 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 1453 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 927401351 7 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 967 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 19181 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])])],
  .node 934692221 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 606943 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 4817 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 942053201 6 [(4, .two), (2, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])]), (1, .node 853 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 949461857 3 [(5, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 146161 19 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 956939099 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 1151 17 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 10139 2 [(1, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])])],
  .node 964484837 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 4920841 19 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 13669 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 972079877 2 [(2, .two), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 2229541 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 37159 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 563 2 [(1, .two), (1, .node 281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 979710101 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 97001 3 [(3, .two), (3, .node 5 2 [(2, .two)]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])])]]

private theorem done_40 : Certified (pairs.drop 40) :=
  fast_block pairs 40 10 certs_40 done_50 (by decide +kernel) (by decide +kernel)

private def certs_30 : List Cert := [
  .node 844311599 17 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 1047533 2 [(2, .two), (1, .node 257 3 [(8, .two)]), (1, .node 1019 2 [(1, .two), (1, .node 509 2 [(2, .two), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 850970639 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 60783617 3 [(10, .two), (1, .node 59359 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 761 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 857690699 2 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 231433 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 9643 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1607 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 864421541 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (2, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 2237 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 871239179 2 [(1, .two), (1, .node 1997 2 [(2, .two), (1, .node 499 7 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 218137 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 877976399 11 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 4889 3 [(3, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 6907 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1151 17 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 884901239 31 [(1, .two), (2, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (2, .node 17 3 [(4, .two)]), (1, .node 9059 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 647 5 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 891793541 3 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 4053607 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 675601 28 [(4, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 563 2 [(1, .two), (1, .node 281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 898821881 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 185707 2 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 181 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 905904899 2 [(1, .two), (1, .node 709 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 638861 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 1879 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 313 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_30 : Certified (pairs.drop 30) :=
  fast_block pairs 30 10 certs_30 done_40 (by decide +kernel) (by decide +kernel)

private def certs_20 : List Cert := [
  .node 780865601 3 [(6, .two), (2, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 16829 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 601 7 [(3, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])])])],
  .node 787036721 3 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 233 3 [(3, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 42223 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 227 2 [(1, .two), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 793186259 2 [(1, .two), (1, .node 2297 5 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 172657 15 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])])])],
  .node 799450187 2 [(1, .two), (1, .node 399725093 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 7687021 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 613 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])],
  .node 805727339 6 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1631027 2 [(1, .two), (1, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 5867 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 419 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 812083817 3 [(3, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1171 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3769 7 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 818465429 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 18601487 5 [(1, .two), (1, .node 479 13 [(1, .two), (1, .node 239 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])])]), (1, .node 19417 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 809 3 [(3, .two), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])])])])],
  .node 824797601 3 [(5, .two), (2, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 4933 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])])],
  .node 831257327 5 [(1, .two), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 409 21 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 9323 2 [(1, .two), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 837703109 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19038707 2 [(1, .two), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 114691 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 3823 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_20 : Certified (pairs.drop 20) :=
  fast_block pairs 20 10 certs_20 done_30 (by decide +kernel) (by decide +kernel)

private def certs_10 : List Cert := [
  .node 722168021 3 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 821 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])],
  .node 727839971 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 17551 3 [(1, .two), (3, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 733545797 2 [(2, .two), (1, .node 183386449 23 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 181931 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 739317311 13 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 2063 5 [(1, .two), (1, .node 1031 14 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])]), (1, .node 35837 2 [(2, .two), (2, .node 17 3 [(4, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 745158101 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 7451581 14 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 124193 3 [(5, .two), (1, .node 3881 13 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 750992069 2 [(2, .two), (1, .node 17 3 [(4, .two)]), (1, .node 11044001 3 [(5, .two), (3, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])])])],
  .node 756819197 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 458123 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 761 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 762795881 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 167 5 [(1, .two), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 1483 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 768723107 2 [(1, .two), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 5413543 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 827 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 1091 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])])])])],
  .node 774753569 3 [(5, .two), (1, .node 24211049 3 [(3, .two), (1, .node 613 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 4937 3 [(3, .two), (1, .node 617 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])]]

private theorem done_10 : Certified (pairs.drop 10) :=
  fast_block pairs 10 10 certs_10 done_20 (by decide +kernel) (by decide +kernel)

private def certs_0 : List Cert := [
  .node 667636577 3 [(5, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 485201 3 [(4, .two), (2, .node 5 2 [(2, .two)]), (1, .node 1213 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])])])],
  .node 672912059 10 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 160753 5 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 678165797 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (3, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 587 2 [(1, .two), (1, .node 293 2 [(2, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 683520527 5 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])]), (1, .node 174101 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 1741 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 688917329 3 [(4, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 3914303 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 279593 3 [(3, .two), (1, .node 34949 2 [(2, .two), (1, .node 8737 5 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 694358369 3 [(5, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])]), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])],
  .node 699842879 13 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 383 5 [(1, .two), (1, .node 191 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 2777 3 [(3, .two), (1, .node 347 2 [(1, .two), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 705373241 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 971 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 710942699 2 [(1, .two), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 257 3 [(8, .two)]), (1, .node 10891 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])],
  .node 716548799 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1117 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])]), (1, .node 45821 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])]]

private theorem done_0 : Certified (pairs.drop 0) :=
  fast_block pairs 0 10 certs_0 done_10 (by decide +kernel) (by decide +kernel)

theorem primes : Certified pairs := by
  simpa only [List.drop_zero] using done_0

#print axioms primes
end Erdos287.R78.B225
