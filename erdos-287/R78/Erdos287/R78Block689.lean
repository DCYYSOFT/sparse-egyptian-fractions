import Erdos287.R78Small

-- Reconstructed from batches/689.csv by tools/block.py.
namespace Erdos287.R78.B689
open Erdos287.R9 Erdos287.R77
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def pairs : List Row := [
  (25574778137,127),
  (25776751307,127),
  (25980518279,127),
  (26185873547,127),
  (26392853369,127),
  (26601450191,127),
  (26811668447,127),
  (27023595569,127),
  (27237200579,127),
  (27452512709,127),
  (27669440537,127),
  (27888137351,127),
  (28108579379,127),
  (28330748447,127),
  (28554674321,127),
  (28780320449,127),
  (29007717929,127),
  (29237002517,127),
  (29468052791,127),
  (29700995351,127),
  (29935687619,127),
  (30172180109,127),
  (30410671817,127),
  (30651042911,127),
  (30893312321,127),
  (31137473981,127),
  (31383534617,127),
  (31631564399,127),
  (31881603011,127),
  (32133531641,127),
  (32387501087,127),
  (32643519479,127),
  (32901513131,127),
  (33161544149,127),
  (33423677219,127),
  (33687871361,127),
  (33954160601,127),
  (34222445489,127),
  (34492878137,127),
  (34765494047,127),
  (35040257429,127),
  (35317234439,127),
  (35596403567,127),
  (35877794321,127),
  (36161340107,127),
  (36447182951,127),
  (36735146807,127),
  (37025446217,127),
  (37318119281,127),
  (37613117561,127),
  (37910425277,127),
  (38209990547,127),
  (38512008389,127),
  (38816447321,127),
  (39123209201,127),
  (39432459107,127),
  (39744144617,127),
  (40058259029,127),
  (40374888161,127),
  (40693744331,127),
  (41015384387,127),
  (41339482157,127),
  (41666134739,127),
  (41995430639,127)]

def prior : Row := (25374297617,127)
def finalPair : Row := (41995430639,127)

theorem count : pairs.length = 64 := by decide +kernel

private theorem done_64 : Certified (pairs.drop 64) := by
  intro r hr
  rw [List.drop_eq_nil_of_le count.le] at hr
  contradiction

private def certs_54 : List Cert := [
  .node 39123209201 3 [(4, .two), (2, .node 5 2 [(2, .two)]), (1, .node 223 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 438601 13 [(3, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 39432459107 2 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 31345357 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 3847 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 641 3 [(7, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 39744144617 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 451638007 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1031137 5 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 467 2 [(1, .two), (1, .node 233 3 [(3, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 40058259029 2 [(2, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 10619899 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 4903 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 40374888161 3 [(5, .two), (1, .node 5 2 [(2, .two)]), (2, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 477019 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 26501 2 [(2, .two), (3, .node 5 2 [(2, .two)]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 40693744331 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 131270143 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 508799 7 [(1, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 3797 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 41015384387 2 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 891638791 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (3, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1187 2 [(1, .two), (1, .node 593 3 [(4, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 41339482157 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1476410077 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 41011391 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 585877 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 48823 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])])])],
  .node 41666134739 2 [(1, .two), (1, .node 701 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 29719069 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 22721 3 [(6, .two), (1, .node 5 2 [(2, .two)]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 41995430639 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2999673617 5 [(4, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 121661 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_54 : Certified (pairs.drop 54) :=
  small_block pairs 54 10 certs_54 done_64 (by decide +kernel) (by decide +kernel)

private def certs_44 : List Cert := [
  .node 36161340107 2 [(1, .two), (1, .node 18080670053 2 [(2, .two), (1, .node 4520167513 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 26905759 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 163 2 [(1, .two), (4, .node 3 2 [(1, .two)])])])])])],
  .node 36447182951 7 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 1327 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])]), (1, .node 2027 2 [(1, .two), (1, .node 1013 3 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 36735146807 5 [(1, .two), (1, .node 31181 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1559 19 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 589063 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 3167 5 [(1, .two), (1, .node 1583 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 37025446217 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 269 2 [(2, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 1564103 5 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 257 3 [(8, .two)])])],
  .node 37318119281 3 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 5387 2 [(1, .two), (1, .node 2693 2 [(2, .two), (1, .node 673 5 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 6661 6 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 37613117561 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 571 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 12967 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2161 23 [(4, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 37910425277 2 [(2, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 587 2 [(1, .two), (1, .node 293 2 [(2, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 556753 11 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1657 11 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 38209990547 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 107279 7 [(1, .two), (1, .node 53639 11 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2063 5 [(1, .two), (1, .node 1031 14 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])])])],
  .node 38512008389 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1375428871 3 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 5094181 10 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 311 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])],
  .node 38816447321 12 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 257 3 [(8, .two)])]]

private theorem done_44 : Certified (pairs.drop 44) :=
  small_block pairs 44 10 certs_44 done_54 (by decide +kernel) (by decide +kernel)

private def certs_34 : List Cert := [
  .node 33423677219 2 [(1, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 249430427 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 1048027 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 24953 3 [(3, .two), (1, .node 3119 7 [(1, .two), (1, .node 1559 19 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 33687871361 3 [(7, .two), (1, .node 5 2 [(2, .two)]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 307 5 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])],
  .node 33954160601 3 [(3, .two), (2, .node 5 2 [(2, .two)]), (1, .node 227 2 [(1, .two), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 747889 11 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 15581 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 34222445489 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 2525269 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1657 11 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 34492878137 3 [(3, .two), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 311 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])]), (1, .node 479 13 [(1, .two), (1, .node 239 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])])])],
  .node 34765494047 5 [(1, .two), (1, .node 48259 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 383 5 [(1, .two), (1, .node 191 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])]), (1, .node 360197 2 [(2, .two), (1, .node 17 3 [(4, .two)]), (1, .node 5297 3 [(4, .two), (1, .node 331 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 35040257429 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 15643 5 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 50909 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 35317234439 7 [(1, .two), (1, .node 211 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 83690129 3 [(4, .two), (1, .node 5230633 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19813 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 35596403567 5 [(1, .two), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 593 3 [(4, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 508709 2 [(2, .two), (1, .node 17 3 [(4, .two)]), (1, .node 7481 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 17 3 [(4, .two)])])])],
  .node 35877794321 6 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 448472429 2 [(2, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 5900953 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3463 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 577 5 [(6, .two), (2, .node 3 2 [(1, .two)])])])])])]]

private theorem done_34 : Certified (pairs.drop 34) :=
  small_block pairs 34 10 certs_34 done_44 (by decide +kernel) (by decide +kernel)

private def certs_24 : List Cert := [
  .node 30893312321 6 [(6, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 7426277 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 12983 5 [(1, .two), (1, .node 6491 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 31137473981 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 167 5 [(1, .two), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 490663 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 27259 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 31383534617 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 15439 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 36299 2 [(1, .two), (1, .node 18149 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 349 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 31631564399 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 44579 2 [(1, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 719 11 [(1, .two), (1, .node 359 7 [(1, .two), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])]), (1, .node 50683 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 8447 5 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])],
  .node 31881603011 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 257 3 [(8, .two)]), (1, .node 83257 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 3469 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (2, .node 17 3 [(4, .two)])])])],
  .node 32133531641 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2713 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 6043 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 32387501087 5 [(1, .two), (1, .node 347 2 [(1, .two), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 4703 5 [(1, .two), (1, .node 2351 13 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])]), (1, .node 9923 2 [(1, .two), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])],
  .node 32643519479 7 [(1, .two), (1, .node 16321759739 2 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 8461 6 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 56737 10 [(5, .two), (2, .node 3 2 [(1, .two)]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 32901513131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 373 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])]), (1, .node 215141 3 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 347 2 [(1, .two), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 33161544149 2 [(2, .two), (1, .node 223 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 37176619 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 6196103 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 281641 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 2347 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])]]

private theorem done_24 : Certified (pairs.drop 24) :=
  small_block pairs 24 10 certs_24 done_34 (by decide +kernel) (by decide +kernel)

private def certs_14 : List Cert := [
  .node 28554674321 6 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 6734593 5 [(8, .two), (2, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 28780320449 3 [(6, .two), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 3716467 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 29007717929 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 1487 5 [(1, .two), (1, .node 743 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 3449 3 [(3, .two), (1, .node 431 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 29237002517 2 [(2, .two), (1, .node 7309250629 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 609104219 2 [(1, .two), (1, .node 2389 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 127481 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 3187 2 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])])],
  .node 29468052791 11 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 15758317 5 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 62533 2 [(2, .two), (4, .node 3 2 [(1, .two)]), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 29700995351 17 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 625943 5 [(1, .two), (1, .node 312971 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 263 5 [(1, .two), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 29935687619 2 [(1, .two), (1, .node 233 3 [(3, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 64239673 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 6481 7 [(4, .two), (4, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 30172180109 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 63386933 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 211 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 10729 7 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 30410671817 5 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 1103 5 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 28961 3 [(5, .two), (1, .node 5 2 [(2, .two)]), (1, .node 181 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 30651042911 13 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 3065104291 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 10069 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 839 11 [(1, .two), (1, .node 419 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])])]]

private theorem done_14 : Certified (pairs.drop 14) :=
  small_block pairs 14 10 certs_14 done_24 (by decide +kernel) (by decide +kernel)

private def certs_4 : List Cert := [
  .node 26392853369 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 16251757 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 15217 10 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 317 2 [(2, .two), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 26601450191 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1163 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 4877 2 [(2, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 26811668447 5 [(1, .two), (1, .node 1063 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 2267 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])]), (1, .node 5563 2 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])],
  .node 27023595569 3 [(4, .two), (1, .node 1688974723 7 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 929029 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 77419 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 27237200579 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 12391811 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 72893 2 [(2, .two), (1, .node 18223 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 3037 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 27452512709 2 [(2, .two), (1, .node 1789 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 3836293 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 319691 10 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 4567 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 761 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])])],
  .node 27669440537 3 [(3, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1229 2 [(2, .two), (1, .node 307 5 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])]), (1, .node 2029 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (2, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 27888137351 7 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 3115993 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 28108579379 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 1277662699 10 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (2, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2953 13 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 28330748447 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 199313 3 [(4, .two), (1, .node 12457 10 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])]]

private theorem done_4 : Certified (pairs.drop 4) :=
  small_block pairs 4 10 certs_4 done_14 (by decide +kernel) (by decide +kernel)

private def certs_0 : List Cert := [
  .node 25574778137 3 [(3, .two), (1, .node 1831 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])]), (1, .node 1745957 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])])])],
  .node 25776751307 2 [(1, .two), (1, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 3547 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 26141 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1307 2 [(1, .two), (1, .node 653 2 [(2, .two), (1, .node 163 2 [(1, .two), (4, .node 3 2 [(1, .two)])])])])])],
  .node 25980518279 7 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 90840973 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 461 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 16421 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 821 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 26185873547 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 167 5 [(1, .two), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 108739 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 863 5 [(1, .two), (1, .node 431 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])]]

private theorem done_0 : Certified (pairs.drop 0) :=
  small_block pairs 0 4 certs_0 done_4 (by decide +kernel) (by decide +kernel)

theorem primes : Certified pairs := by
  simpa only [List.drop_zero] using done_0

#print axioms primes
end Erdos287.R78.B689
