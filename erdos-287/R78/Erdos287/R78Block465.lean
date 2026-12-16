import Erdos287.R78Small

-- Reconstructed from batches/465.csv by tools/block.py.
namespace Erdos287.R78.B465
open Erdos287.R9 Erdos287.R77
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def pairs : List Row := [
  (4389086309,127),
  (4423746521,127),
  (4458666101,127),
  (4493882567,127),
  (4529374301,127),
  (4565059409,127),
  (4601114237,127),
  (4637390969,127),
  (4673773421,127),
  (4710681389,127),
  (4747890887,127),
  (4785106877,127),
  (4822806161,127),
  (4860879161,127),
  (4899238661,127),
  (4937948069,127),
  (4976975057,127),
  (5016277727,127),
  (5055902279,127),
  (5095859459,127),
  (5136100961,127),
  (5176700741,127),
  (5217622589,127),
  (5258832767,127),
  (5300372027,127),
  (5342174471,127),
  (5384162279,127),
  (5426704187,127),
  (5469446471,127),
  (5512679279,127),
  (5556217181,127),
  (5600134367,127),
  (5644322399,127),
  (5688925877,127),
  (5733837611,127),
  (5779099811,127),
  (5824759019,127),
  (5870797529,127),
  (5917178549,127),
  (5963953091,127),
  (6011080577,127),
  (6058538309,127),
  (6106339919,127),
  (6154503371,127),
  (6203137049,127),
  (6252093707,127),
  (6301494317,127),
  (6351307037,127),
  (6401468441,127),
  (6451898489,127),
  (6502880921,127),
  (6554281931,127),
  (6605998559,127),
  (6658110731,127),
  (6710703731,127),
  (6763740461,127),
  (6817204469,127),
  (6870977537,127),
  (6925251167,127),
  (6979947791,127),
  (7035123857,127),
  (7090732241,127),
  (7146778211,127),
  (7203271847,127),
  (7260110309,127),
  (7317474239,127),
  (7375185677,127),
  (7433449601,127),
  (7492183889,127),
  (7551388847,127),
  (7611038441,127),
  (7671190097,127),
  (7731711521,127),
  (7792804289,127),
  (7854402011,127),
  (7916431931,127),
  (7978997801,127),
  (8042052131,127),
  (8105589071,127),
  (8169651401,127)]

def prior : Row := (4354722677,127)
def finalPair : Row := (8169651401,127)

theorem count : pairs.length = 80 := by decide +kernel

private theorem done_80 : Certified (pairs.drop 80) := by
  intro r hr
  rw [List.drop_eq_nil_of_le count.le] at hr
  contradiction

private def certs_70 : List Cert := [
  .node 7611038441 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 190275961 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 7671190097 3 [(4, .two), (1, .node 479449381 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7990823 5 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1217 3 [(6, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 7731711521 6 [(5, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 218657 3 [(5, .two), (1, .node 6833 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 7792804289 3 [(6, .two), (1, .node 121762567 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 6764587 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 7854402011 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2683 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 3217 5 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 7916431931 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 2953 13 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 24371 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 2437 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 7978997801 13 [(3, .two), (2, .node 5 2 [(2, .two)]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 353053 2 [(2, .two), (3, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 467 2 [(1, .two), (1, .node 233 3 [(3, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 8042052131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (2, .node 17 3 [(4, .two)]), (1, .node 331 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1201 11 [(4, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])])],
  .node 8105589071 13 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 5813 2 [(2, .two), (1, .node 1453 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 139439 11 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 8169651401 3 [(3, .two), (2, .node 5 2 [(2, .two)]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1873 10 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]]

private theorem done_70 : Certified (pairs.drop 70) :=
  small_block pairs 70 10 certs_70 done_80 (by decide +kernel) (by decide +kernel)

private def certs_60 : List Cert := [
  .node 7035123857 3 [(4, .two), (1, .node 10687 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])]), (1, .node 41143 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 6857 3 [(3, .two), (1, .node 857 3 [(3, .two), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 7090732241 3 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 4001 3 [(5, .two), (3, .node 5 2 [(2, .two)])]), (1, .node 22153 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 7146778211 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 4997747 2 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 211 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 911 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 7203271847 5 [(1, .two), (1, .node 3601635923 2 [(1, .two), (1, .node 1800817961 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 671947 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 10181 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 509 2 [(2, .two), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])])],
  .node 7260110309 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 331 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 498497 3 [(6, .two), (1, .node 7789 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 7317474239 11 [(1, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1973 2 [(2, .two), (1, .node 17 3 [(4, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 50119 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 8353 5 [(5, .two), (2, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 7375185677 2 [(2, .two), (1, .node 7927 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1321 13 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 232597 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 7433449601 3 [(7, .two), (2, .node 5 2 [(2, .two)]), (1, .node 2322953 3 [(3, .two), (1, .node 290369 3 [(6, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 349 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 7492183889 3 [(4, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 1201 11 [(4, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])])],
  .node 7551388847 5 [(1, .two), (1, .node 523 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 613 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 11777 3 [(9, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]]

private theorem done_60 : Certified (pairs.drop 60) :=
  small_block pairs 60 10 certs_60 done_70 (by decide +kernel) (by decide +kernel)

private def certs_50 : List Cert := [
  .node 6502880921 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1543 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 257 3 [(8, .two)])]), (1, .node 105361 17 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 439 15 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 6554281931 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 6833 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 6605998559 37 [(1, .two), (1, .node 3302999279 13 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 40280479 7 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 33071 11 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 3307 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 6658110731 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 665811073 5 [(7, .two), (2, .node 3 2 [(1, .two)]), (2, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1601 3 [(6, .two), (2, .node 5 2 [(2, .two)])])])],
  .node 6710703731 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 671070373 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 53617 5 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1117 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])],
  .node 6763740461 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 17799317 2 [(2, .two), (1, .node 4449829 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 6079 17 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1013 3 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 6817204469 2 [(2, .two), (1, .node 1704301117 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 699631 11 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 23321 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 6870977537 3 [(10, .two), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 317 2 [(2, .two), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 347 2 [(1, .two), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 6925251167 5 [(1, .two), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 19344277 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2647 3 [(1, .two), (3, .node 3 2 [(1, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 6979947791 11 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 2129 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 327851 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])]]

private theorem done_50 : Certified (pairs.drop 50) :=
  small_block pairs 50 10 certs_50 done_60 (by decide +kernel) (by decide +kernel)

private def certs_40 : List Cert := [
  .node 6011080577 3 [(7, .two), (1, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 337853 2 [(2, .two), (1, .node 84463 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2011 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 6058538309 2 [(2, .two), (1, .node 701 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2160677 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 77167 21 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 1429 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])])])])],
  .node 6106339919 7 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 21317 2 [(2, .two), (2, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 6154503371 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 599 7 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 3181 7 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 6203137049 3 [(3, .two), (1, .node 775392131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 257 3 [(8, .two)]), (1, .node 4133 2 [(2, .two), (1, .node 1033 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 6252093707 2 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 183885109 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 1393069 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 116089 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 691 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 6301494317 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 121182583 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 20197097 3 [(3, .two), (1, .node 2524637 2 [(2, .two), (1, .node 17 3 [(4, .two)]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])]), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])],
  .node 6351307037 2 [(2, .two), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])]), (1, .node 10515409 26 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 219071 13 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1153 5 [(7, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 6401468441 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1649863 3 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 30553 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 6451898489 6 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 181 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 636533 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 12241 7 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)])])])]]

private theorem done_40 : Certified (pairs.drop 40) :=
  small_block pairs 40 10 certs_40 done_50 (by decide +kernel) (by decide +kernel)

private def certs_30 : List Cert := [
  .node 5556217181 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 170123 2 [(1, .two), (1, .node 85061 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 4253 2 [(2, .two), (1, .node 1063 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])])],
  .node 5600134367 5 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 853 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 877 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 5644322399 7 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 533389 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 44449 13 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 463 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 5688925877 2 [(2, .two), (1, .node 373 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])]), (1, .node 953 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])]), (1, .node 4001 3 [(5, .two), (3, .node 5 2 [(2, .two)])])],
  .node 5733837611 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 313 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 10589 2 [(2, .two), (1, .node 2647 3 [(1, .two), (3, .node 3 2 [(1, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 5779099811 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 12097 5 [(6, .two), (3, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 5824759019 2 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 224029193 3 [(3, .two), (1, .node 28003649 3 [(6, .two), (1, .node 437557 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 5209 17 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 5870797529 3 [(3, .two), (1, .node 733849691 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 54319 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 823 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])])])])],
  .node 5917178549 2 [(2, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 36080357 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 827 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 839 11 [(1, .two), (1, .node 419 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 5963953091 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 35082077 2 [(2, .two), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 143779 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 773 2 [(2, .two), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_30 : Certified (pairs.drop 30) :=
  small_block pairs 30 10 certs_30 done_40 (by decide +kernel) (by decide +kernel)

private def certs_20 : List Cert := [
  .node 5136100961 3 [(5, .two), (1, .node 5 2 [(2, .two)]), (1, .node 32100631 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 1070021 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 7643 2 [(1, .two), (1, .node 3821 3 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 191 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])])])],
  .node 5176700741 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 311 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])]), (1, .node 313 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2659 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 443 2 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])])])],
  .node 5217622589 2 [(2, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 509 2 [(2, .two), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 1663 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 277 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 5258832767 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 1335407 5 [(1, .two), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 11317 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 5300372027 2 [(1, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 1214011 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 5342174471 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 9054533 2 [(2, .two), (1, .node 2263633 10 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 6737 3 [(4, .two), (1, .node 421 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 5384162279 11 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 619 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])]), (1, .node 20809 7 [(3, .two), (2, .node 3 2 [(1, .two)]), (2, .node 17 3 [(4, .two)])])],
  .node 5426704187 2 [(1, .two), (1, .node 8941 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 303473 3 [(4, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1459 3 [(1, .two), (6, .node 3 2 [(1, .two)])])])],
  .node 5469446471 11 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 577 5 [(6, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 947911 15 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1663 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 277 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 5512679279 7 [(1, .two), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 2963 2 [(1, .two), (1, .node 1481 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 15767 5 [(1, .two), (1, .node 7883 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 563 2 [(1, .two), (1, .node 281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])]]

private theorem done_20 : Certified (pairs.drop 20) :=
  small_block pairs 20 10 certs_20 done_30 (by decide +kernel) (by decide +kernel)

private def certs_10 : List Cert := [
  .node 4747890887 5 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])]), (1, .node 827447 5 [(1, .two), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 5237 3 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 17 3 [(4, .two)])])])],
  .node 4785106877 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 108752429 2 [(2, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1430953 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 547 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 4822806161 3 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 3546181 10 [(2, .two), (4, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 4860879161 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1213 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])]), (1, .node 100183 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 283 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 4899238661 10 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 244961933 2 [(2, .two), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 223 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 5843 2 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 4937948069 2 [(2, .two), (1, .node 229 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 5390773 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 457 13 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 983 5 [(1, .two), (1, .node 491 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 4976975057 3 [(4, .two), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2374511 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 2351 13 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 5016277727 5 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 86487547 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 74687 5 [(1, .two), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 349 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 5055902279 14 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 361135877 2 [(2, .two), (1, .node 90283969 7 [(6, .two), (2, .node 3 2 [(1, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 3823 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 5095859459 2 [(1, .two), (1, .node 2547929729 3 [(7, .two), (1, .node 19905701 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 2971 10 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])]]

private theorem done_10 : Certified (pairs.drop 10) :=
  small_block pairs 10 10 certs_10 done_20 (by decide +kernel) (by decide +kernel)

private def certs_0 : List Cert := [
  .node 4389086309 2 [(2, .two), (1, .node 6571 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 166987 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 9277 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 773 2 [(2, .two), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 4423746521 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 110593663 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 18432277 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1536023 5 [(1, .two), (1, .node 191 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 4021 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 4458666101 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 6369523 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 947 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 4493882567 5 [(1, .two), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 577 5 [(6, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 63839 29 [(1, .two), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 541 2 [(2, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 4529374301 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 4117613 2 [(2, .two), (1, .node 1029403 7 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 1733 2 [(2, .two), (1, .node 433 5 [(4, .two), (3, .node 3 2 [(1, .two)])])])])])],
  .node 4565059409 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 839 11 [(1, .two), (1, .node 419 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 4601114237 2 [(2, .two), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 239 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])]), (1, .node 46727 5 [(1, .two), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 383 5 [(1, .two), (1, .node 191 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 4637390969 3 [(3, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 569 3 [(3, .two), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 1223 5 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 4673773421 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 10160377 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 331 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1279 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 4710681389 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 4103381 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1031 14 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])]]

private theorem done_0 : Certified (pairs.drop 0) :=
  small_block pairs 0 10 certs_0 done_10 (by decide +kernel) (by decide +kernel)

theorem primes : Certified pairs := by
  simpa only [List.drop_zero] using done_0

#print axioms primes
end Erdos287.R78.B465
