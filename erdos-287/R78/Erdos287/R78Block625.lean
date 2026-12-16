import Erdos287.R78Small

-- Reconstructed from batches/625.csv by tools/block.py.
namespace Erdos287.R78.B625
open Erdos287.R9 Erdos287.R77
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def pairs : List Row := [
  (15453185831,127),
  (15575313389,127),
  (15698404901,127),
  (15822469829,127),
  (15947429591,127),
  (16073479427,127),
  (16200457811,127),
  (16328473949,127),
  (16457537627,127),
  (16587629057,127),
  (16718743781,127),
  (16850804021,127),
  (16983945281,127),
  (17118115979,127),
  (17253417971,127),
  (17389735679,127),
  (17527187081,127),
  (17665643921,127),
  (17805285437,127),
  (17946004211,127),
  (18087849569,127),
  (18230818517,127),
  (18374920397,127),
  (18520138229,127),
  (18666473789,127),
  (18814003517,127),
  (18962703521,127),
  (19112604341,127),
  (19263675467,127),
  (19415880329,127),
  (19569355679,127),
  (19723999901,127),
  (19879873487,127),
  (20037010601,127),
  (20195378081,127),
  (20355014429,127),
  (20515889087,127),
  (20678056121,127),
  (20841486917,127),
  (21006146279,127),
  (21172080971,127),
  (21339409229,127),
  (21508074089,127),
  (21678097061,127),
  (21849463949,127),
  (22022109881,127),
  (22196114639,127),
  (22371551057,127),
  (22548330719,127),
  (22726483277,127),
  (22906063487,127),
  (23087121419,127),
  (23269588409,127),
  (23453440037,127),
  (23638831439,127),
  (23825651471,127),
  (24013977941,127),
  (24203803577,127),
  (24395011547,127),
  (24587707961,127),
  (24782051681,127),
  (24977915849,127),
  (25175336717,127),
  (25374297617,127)]

def prior : Row := (15331988891,127)
def finalPair : Row := (25374297617,127)

theorem count : pairs.length = 64 := by decide +kernel

private theorem done_64 : Certified (pairs.drop 64) := by
  intro r hr
  rw [List.drop_eq_nil_of_le count.le] at hr
  contradiction

private def certs_54 : List Cert := [
  .node 23638831439 11 [(1, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 274870133 2 [(2, .two), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])]), (1, .node 433 5 [(4, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 1051 7 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 23825651471 13 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 419 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 14543 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 661 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 24013977941 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1823 5 [(1, .two), (1, .node 911 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 658639 7 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 12197 2 [(2, .two), (1, .node 3049 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 24203803577 3 [(3, .two), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 26774119 3 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 367 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 24395011547 2 [(1, .two), (1, .node 49171 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 248063 5 [(1, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 4001 3 [(5, .two), (3, .node 5 2 [(2, .two)])])])],
  .node 24587707961 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 614692699 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 1187 2 [(1, .two), (1, .node 593 3 [(4, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 5077 2 [(2, .two), (3, .node 3 2 [(1, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 24782051681 3 [(5, .two), (1, .node 5 2 [(2, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 2121751 6 [(1, .two), (2, .node 3 2 [(1, .two)]), (3, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])],
  .node 24977915849 3 [(3, .two), (1, .node 3122239481 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 78055987 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13009331 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])])])])])],
  .node 25175336717 2 [(2, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 203026909 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 56209 7 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1171 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 25374297617 3 [(4, .two), (1, .node 1585893601 7 [(5, .two), (3, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 73421 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 3671 13 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 367 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])])]]

private theorem done_54 : Certified (pairs.drop 54) :=
  small_block pairs 54 10 certs_54 done_64 (by decide +kernel) (by decide +kernel)

private def certs_44 : List Cert := [
  .node 21849463949 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 419 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 1002821 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 22022109881 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 967 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 4483 2 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 22196114639 17 [(1, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 16447 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2741 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])])]), (1, .node 21767 5 [(1, .two), (1, .node 10883 2 [(1, .two), (1, .node 5441 3 [(6, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)])])])])],
  .node 22371551057 3 [(4, .two), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 4969 11 [(3, .two), (3, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 5987 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 22548330719 13 [(1, .two), (1, .node 11274165359 7 [(1, .two), (1, .node 6679 7 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 844001 3 [(5, .two), (3, .node 5 2 [(2, .two)]), (1, .node 211 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 22726483277 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 14207 5 [(1, .two), (1, .node 7103 5 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 57131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 22906063487 5 [(1, .two), (1, .node 11453031743 5 [(1, .two), (1, .node 5726515871 13 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 572651587 2 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2903 5 [(1, .two), (1, .node 1451 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])])],
  .node 23087121419 2 [(1, .two), (1, .node 11543560709 2 [(2, .two), (1, .node 2885890177 5 [(7, .two), (2, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1471 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 23269588409 3 [(3, .two), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 3137 3 [(6, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 23453440037 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 451027693 5 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 211 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 59377 5 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1237 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])])]]

private theorem done_44 : Certified (pairs.drop 44) :=
  small_block pairs 44 10 certs_44 done_54 (by decide +kernel) (by decide +kernel)

private def certs_34 : List Cert := [
  .node 20195378081 3 [(5, .two), (1, .node 5 2 [(2, .two)]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 283 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 3947 2 [(1, .two), (1, .node 1973 2 [(2, .two), (1, .node 17 3 [(4, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 20355014429 3 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 71069 2 [(2, .two), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 163 2 [(1, .two), (4, .node 3 2 [(1, .two)])])])],
  .node 20515889087 5 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19031437 2 [(2, .two), (4, .node 3 2 [(1, .two)]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])]), (1, .node 389 2 [(2, .two), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 20678056121 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 163 2 [(1, .two), (4, .node 3 2 [(1, .two)])]), (1, .node 3171481 28 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 20841486917 2 [(2, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 3303977 3 [(3, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 31769 6 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (2, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 21006146279 19 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13033 5 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 181 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])]), (1, .node 61991 13 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 6199 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1033 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 21172080971 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 35884883 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (2, .node 293 2 [(2, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 21339409229 2 [(2, .two), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 409397 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 7873 5 [(6, .two), (1, .node 3 2 [(1, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 21508074089 3 [(3, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1667 2 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])]), (1, .node 70121 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1753 7 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 21678097061 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 63759109 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 759037 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1471 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_34 : Certified (pairs.drop 34) :=
  small_block pairs 34 10 certs_34 done_44 (by decide +kernel) (by decide +kernel)

private def certs_24 : List Cert := [
  .node 18666473789 2 [(2, .two), (1, .node 21191 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 163 2 [(1, .two), (4, .node 3 2 [(1, .two)])])]), (1, .node 220217 3 [(3, .two), (1, .node 27527 5 [(1, .two), (1, .node 13763 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 983 5 [(1, .two), (1, .node 491 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 18814003517 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 61084427 2 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 569 3 [(3, .two), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 4129 13 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 18962703521 7 [(5, .two), (1, .node 5 2 [(2, .two)]), (1, .node 118516897 10 [(5, .two), (2, .node 3 2 [(1, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 10037 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 19112604341 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 955630217 3 [(3, .two), (1, .node 119453777 3 [(4, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 574297 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23929 7 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 997 7 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])])])])])],
  .node 19263675467 2 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 107473 5 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2239 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 373 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])],
  .node 19415880329 3 [(3, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 7151 7 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 26107 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 229 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 19569355679 11 [(1, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 145253 2 [(2, .two), (1, .node 36313 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 19723999901 3 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 17930909 2 [(2, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3323 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])])])])],
  .node 19879873487 10 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 155557 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 20037010601 3 [(3, .two), (2, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 359 7 [(1, .two), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 9623 5 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 283 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])]]

private theorem done_24 : Certified (pairs.drop 24) :=
  small_block pairs 24 10 certs_24 done_34 (by decide +kernel) (by decide +kernel)

private def certs_14 : List Cert := [
  .node 17253417971 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 163 2 [(1, .two), (4, .node 3 2 [(1, .two)])]), (1, .node 17971 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 599 7 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 17389735679 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1242123977 3 [(3, .two), (1, .node 347 2 [(1, .two), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 447451 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 17527187081 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 33706129 11 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 702211 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 263 5 [(1, .two), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 17665643921 3 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 18191 29 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 17805285437 2 [(2, .two), (1, .node 4451321359 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 7493807 5 [(1, .two), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 25147 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 17946004211 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])]), (1, .node 117671 11 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (2, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])],
  .node 18087849569 3 [(5, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 311 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])]), (1, .node 27127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])])],
  .node 18230818517 2 [(2, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (2, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])]), (1, .node 503 5 [(1, .two), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])])])],
  .node 18374920397 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 6133151 13 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 122663 5 [(1, .two), (1, .node 61331 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 6133 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])])])],
  .node 18520138229 2 [(2, .two), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 43271351 7 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 27917 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 997 7 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])])])]]

private theorem done_14 : Certified (pairs.drop 14) :=
  small_block pairs 14 10 certs_14 done_24 (by decide +kernel) (by decide +kernel)

private def certs_4 : List Cert := [
  .node 15947429591 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 491 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 787 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 4127 5 [(1, .two), (1, .node 2063 5 [(1, .two), (1, .node 1031 14 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])])],
  .node 16073479427 2 [(1, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 1100471 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 16200457811 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 8731 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 185551 11 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 1237 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])],
  .node 16328473949 2 [(2, .two), (1, .node 4082118487 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 680353081 13 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 4817 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 16457537627 2 [(1, .two), (1, .node 9323 2 [(1, .two), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 882631 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 467 2 [(1, .two), (1, .node 233 3 [(3, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 16587629057 3 [(9, .two), (1, .node 32397713 3 [(4, .two), (1, .node 937 5 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2161 23 [(4, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 16718743781 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 22592897 3 [(7, .two), (1, .node 176507 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 16850804021 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 20549761 23 [(7, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 16983945281 3 [(6, .two), (1, .node 5 2 [(2, .two)]), (1, .node 53074829 2 [(2, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 17033 3 [(3, .two), (1, .node 2129 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 17118115979 2 [(1, .two), (1, .node 1511 11 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])])]), (1, .node 5664499 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19267 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])]]

private theorem done_4 : Certified (pairs.drop 4) :=
  small_block pairs 4 10 certs_4 done_14 (by decide +kernel) (by decide +kernel)

private def certs_0 : List Cert := [
  .node 15453185831 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 2203 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 367 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])]), (1, .node 36919 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 293 2 [(2, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 15575313389 2 [(2, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 2004029 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 2267 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])],
  .node 15698404901 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 2573509 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 30637 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 15822469829 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 3767 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 269 2 [(2, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 95461 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]]

private theorem done_0 : Certified (pairs.drop 0) :=
  small_block pairs 0 4 certs_0 done_4 (by decide +kernel) (by decide +kernel)

theorem primes : Certified pairs := by
  simpa only [List.drop_zero] using done_0

#print axioms primes
end Erdos287.R78.B625
