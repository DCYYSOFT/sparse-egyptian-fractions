import Erdos287.R78Small

-- Reconstructed from batches/545.csv by tools/block.py.
namespace Erdos287.R78.B545
open Erdos287.R9 Erdos287.R77
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def pairs : List Row := [
  (8234223269,127),
  (8299307717,127),
  (8364779639,127),
  (8430873047,127),
  (8497510319,127),
  (8564492087,127),
  (8632054337,127),
  (8700272249,127),
  (8769020651,127),
  (8838307469,127),
  (8908116641,127),
  (8978462267,127),
  (9049366367,127),
  (9120868301,127),
  (9192951821,127),
  (9265564571,127),
  (9338767547,127),
  (9412492979,127),
  (9486846137,127),
  (9561761087,127),
  (9637290671,127),
  (9713425901,127),
  (9790144151,127),
  (9867451589,127),
  (9945403577,127),
  (10024009157,127),
  (10103216129,127),
  (10183081907,127),
  (10263552737,127),
  (10344631229,127),
  (10426309067,127),
  (10508694887,127),
  (10591731551,127),
  (10675404347,127),
  (10759710719,127),
  (10844711639,127),
  (10930414511,127),
  (11016815261,127),
  (11103903851,127),
  (11191675031,127),
  (11280107099,127),
  (11369186429,127),
  (11458862609,127),
  (11549404949,127),
  (11640588797,127),
  (11732606159,127),
  (11825289011,127),
  (11918628437,127),
  (12012834839,127),
  (12107709851,127),
  (12203382839,127),
  (12299850977,127),
  (12396801467,127),
  (12494734517,127),
  (12593393357,127),
  (12692924339,127),
  (12793219847,127),
  (12894152987,127),
  (12995982887,127),
  (13098697739,127),
  (13202212949,127),
  (13306560959,127),
  (13411745597,127),
  (13517736719,127),
  (13624499729,127),
  (13732191251,127),
  (13840726877,127),
  (13950097079,127),
  (14060362457,127),
  (14171502731,127),
  (14283480509,127),
  (14396371127,127),
  (14510089859,127),
  (14624746079,127),
  (14740347929,127),
  (14856844031,127),
  (14974156007,127),
  (15092513717,127),
  (15211820357,127),
  (15331988891,127)]

def prior : Row := (8169651401,127)
def finalPair : Row := (15331988891,127)

theorem count : pairs.length = 80 := by decide +kernel

private theorem done_80 : Certified (pairs.drop 80) := by
  intro r hr
  rw [List.drop_eq_nil_of_le count.le] at hr
  contradiction

private def certs_70 : List Cert := [
  .node 14283480509 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (2, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 899237 5 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17293 7 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 14396371127 5 [(1, .two), (1, .node 7198185563 2 [(1, .two), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 661 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 89261 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 4463 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 14510089859 2 [(1, .two), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 907 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])])]), (1, .node 66107 2 [(1, .two), (1, .node 33053 2 [(2, .two), (1, .node 8263 3 [(1, .two), (5, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])],
  .node 14624746079 11 [(1, .two), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 2389 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 29717 2 [(2, .two), (1, .node 17 3 [(4, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 14740347929 3 [(3, .two), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 642673 7 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 4463 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 14856844031 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 1031 14 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])]), (1, .node 1481 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 14974156007 5 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 743 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 530359 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 2389 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 15092513717 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 77002621 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 55799 7 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1213 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])])])])],
  .node 15211820357 2 [(2, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 8849 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 22619 2 [(1, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 263 5 [(1, .two), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 15331988891 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1533198889 7 [(3, .two), (3, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 8951 13 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])]]

private theorem done_70 : Certified (pairs.drop 70) :=
  small_block pairs 70 10 certs_70 done_80 (by decide +kernel) (by decide +kernel)

private def certs_60 : List Cert := [
  .node 13202212949 2 [(2, .two), (1, .node 3300553237 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 42929 3 [(4, .two), (1, .node 2683 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])])])],
  .node 13306560959 29 [(1, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1531 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 101063 7 [(1, .two), (3, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 13411745597 2 [(2, .two), (1, .node 1607 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 2086457 3 [(3, .two), (1, .node 260807 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1433 3 [(3, .two), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 13517736719 7 [(1, .two), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 95195329 14 [(6, .two), (1, .node 3 2 [(1, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 4909 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 409 21 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])],
  .node 13624499729 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 229 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 479 13 [(1, .two), (1, .node 239 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])])]), (1, .node 1109 2 [(2, .two), (1, .node 277 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 13732191251 2 [(1, .two), (4, .node 5 2 [(2, .two)]), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 56921 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1423 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 13840726877 2 [(2, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 119316611 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 27943 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 4657 15 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 13950097079 7 [(1, .two), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 4919 13 [(1, .two), (1, .node 2459 2 [(1, .two), (1, .node 1229 2 [(2, .two), (1, .node 307 5 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])])])])]), (1, .node 13009 7 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 14060362457 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 1759 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 293 2 [(2, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 3037 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 14171502731 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 259219 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 14401 11 [(6, .two), (2, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])])])]]

private theorem done_60 : Certified (pairs.drop 60) :=
  small_block pairs 60 10 certs_60 done_70 (by decide +kernel) (by decide +kernel)

private def certs_50 : List Cert := [
  .node 12203382839 7 [(1, .two), (1, .node 6101691419 2 [(1, .two), (1, .node 3050845709 2 [(2, .two), (1, .node 19141 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 39847 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 229 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])])],
  .node 12299850977 3 [(5, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 54910049 3 [(5, .two), (1, .node 547 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3137 3 [(6, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 12396801467 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 885485819 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 409 21 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 154643 2 [(1, .two), (1, .node 167 5 [(1, .two), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 463 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 12494734517 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 283971239 13 [(1, .two), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 7121 3 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 12593393357 2 [(2, .two), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])]), (1, .node 839 11 [(1, .two), (1, .node 419 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 24851 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 12692924339 2 [(1, .two), (1, .node 6346462169 3 [(3, .two), (1, .node 17 3 [(4, .two)]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 236879 11 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 6967 5 [(1, .two), (4, .node 3 2 [(1, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 12793219847 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 581509993 15 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 3461369 3 [(3, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 5927 5 [(1, .two), (1, .node 2963 2 [(1, .two), (1, .node 1481 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])])])])],
  .node 12894152987 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 45084451 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (2, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 12995982887 5 [(1, .two), (1, .node 6497991443 2 [(1, .two), (1, .node 6619 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1103 5 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 490859 2 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 14437 5 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 401 3 [(4, .two), (2, .node 5 2 [(2, .two)])])])])])],
  .node 13098697739 2 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 493211 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]]

private theorem done_50 : Certified (pairs.drop 50) :=
  small_block pairs 50 10 certs_50 done_60 (by decide +kernel) (by decide +kernel)

private def certs_40 : List Cert := [
  .node 11280107099 2 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 433850273 3 [(5, .two), (1, .node 13557821 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 677891 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 67789 6 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 269 2 [(2, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])])],
  .node 11369186429 2 [(2, .two), (1, .node 2842296607 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 487 3 [(1, .two), (5, .node 3 2 [(1, .two)])]), (1, .node 19073 3 [(7, .two), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 11458862609 3 [(4, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 37693627 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 6282271 6 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (2, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 11549404949 2 [(2, .two), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 26984591 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 563 2 [(1, .two), (1, .node 281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 4793 3 [(3, .two), (1, .node 599 7 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 11640588797 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 293 2 [(2, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 268439 13 [(1, .two), (1, .node 134219 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 9587 2 [(1, .two), (1, .node 4793 3 [(3, .two), (1, .node 599 7 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])])],
  .node 11732606159 7 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2711 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 11825289011 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 10848889 19 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2843 2 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 11918628437 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 191 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 859 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 12012834839 11 [(1, .two), (1, .node 6006417419 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 257 3 [(8, .two)]), (1, .node 9371 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 937 5 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 12107709851 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3065243 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 1289 6 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])]]

private theorem done_40 : Certified (pairs.drop 40) :=
  small_block pairs 40 10 certs_40 done_50 (by decide +kernel) (by decide +kernel)

private def certs_30 : List Cert := [
  .node 10426309067 5 [(1, .two), (2, .node 17 3 [(4, .two)]), (1, .node 18038597 2 [(2, .two), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 43783 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7297 5 [(7, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 10508694887 5 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 8623 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 479 13 [(1, .two), (1, .node 239 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])])])]), (1, .node 11497 7 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 479 13 [(1, .two), (1, .node 239 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])])])])],
  .node 10591731551 7 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 211834631 13 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 797 2 [(2, .two), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 3797 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 10675404347 2 [(1, .two), (1, .node 7027 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1171 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 759599 11 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 337 10 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 10759710719 7 [(1, .two), (1, .node 1181 7 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 4555339 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 759223 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 42179 2 [(1, .two), (1, .node 21089 3 [(5, .two), (1, .node 659 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])])])],
  .node 10844711639 11 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 397 5 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 13171 11 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 439 15 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 10930414511 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 5051 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])]), (1, .node 216401 3 [(4, .two), (2, .node 5 2 [(2, .two)]), (1, .node 541 2 [(2, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 11016815261 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 4552403 2 [(1, .two), (1, .node 2276201 6 [(3, .two), (2, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 599 7 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 11103903851 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2081 3 [(5, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 8209 7 [(4, .two), (3, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 11191675031 11 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13187 2 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 347 2 [(1, .two), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])]), (1, .node 84869 3 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 433 5 [(4, .two), (3, .node 3 2 [(1, .two)])])])]]

private theorem done_30 : Certified (pairs.drop 30) :=
  small_block pairs 30 10 certs_30 done_40 (by decide +kernel) (by decide +kernel)

private def certs_20 : List Cert := [
  .node 9637290671 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (2, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 81901 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 9713425901 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 358429 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])])])],
  .node 9790144151 7 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 10531 3 [(1, .two), (4, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 18593 3 [(5, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 9867451589 2 [(2, .two), (1, .node 2466862897 5 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 51392977 5 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 13553 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 9945403577 3 [(3, .two), (1, .node 1243175447 5 [(1, .two), (1, .node 277 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 719 11 [(1, .two), (1, .node 359 7 [(1, .two), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])]), (1, .node 3121 7 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 10024009157 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 8325589 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 693799 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 16519 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2753 3 [(6, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 10103216129 3 [(11, .two), (1, .node 1481 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 3331 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 10183081907 2 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 299502409 7 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 6823 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 379 2 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 10263552737 3 [(5, .two), (1, .node 320736023 5 [(1, .two), (1, .node 160368011 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 1457891 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 353 3 [(5, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 10344631229 2 [(2, .two), (1, .node 2586157807 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 809 3 [(3, .two), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])]), (1, .node 532789 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1531 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)])])])])]]

private theorem done_20 : Certified (pairs.drop 20) :=
  small_block pairs 20 10 certs_20 done_30 (by decide +kernel) (by decide +kernel)

private def certs_10 : List Cert := [
  .node 8908116641 3 [(5, .two), (1, .node 5 2 [(2, .two)]), (1, .node 4231 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 13159 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 8978462267 2 [(1, .two), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])]), (1, .node 2903 5 [(1, .two), (1, .node 1451 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 9049366367 5 [(1, .two), (1, .node 4524683183 5 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 503 5 [(1, .two), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])])]), (1, .node 5003 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 9120868301 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 165533 2 [(2, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1427 2 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 9192951821 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 35357507 2 [(1, .two), (1, .node 1063 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 16631 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1663 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 277 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 9265564571 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 54503321 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 10729 7 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 9338767547 2 [(1, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 809 3 [(3, .two), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])]), (1, .node 186187 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 9412492979 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 672320927 5 [(1, .two), (1, .node 449 3 [(6, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 748687 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 124781 3 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 367 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 9486846137 3 [(3, .two), (1, .node 1185855767 5 [(1, .two), (1, .node 592927883 2 [(1, .two), (1, .node 296463941 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 14823197 2 [(2, .two), (1, .node 3705799 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 32507 2 [(1, .two), (1, .node 16253 2 [(2, .two), (1, .node 17 3 [(4, .two)]), (1, .node 239 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])])])])])])])])])],
  .node 9561761087 5 [(1, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 154221953 3 [(7, .two), (1, .node 1204859 2 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 35437 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2953 13 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])])])]]

private theorem done_10 : Certified (pairs.drop 10) :=
  small_block pairs 10 10 certs_10 done_20 (by decide +kernel) (by decide +kernel)

private def certs_0 : List Cert := [
  .node 8234223269 2 [(2, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 108345043 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 491 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 8299307717 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 809 3 [(3, .two), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])]), (1, .node 366383 5 [(1, .two), (1, .node 183191 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2617 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])])])])])],
  .node 8364779639 13 [(1, .two), (1, .node 229 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 18263711 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1826371 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 223 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 8430873047 5 [(1, .two), (1, .node 4215436523 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 191610751 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (3, .node 5 2 [(2, .two)]), (1, .node 449 3 [(6, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 569 3 [(3, .two), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 8497510319 7 [(1, .two), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 35113679 19 [(1, .two), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 111827 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 8564492087 5 [(1, .two), (1, .node 4282246043 2 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 125948413 2 [(2, .two), (3, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 37619 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2687 5 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 8632054337 3 [(6, .two), (1, .node 134875849 7 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5619827 5 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 2467 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])])])])])],
  .node 8700272249 3 [(3, .two), (1, .node 5641 14 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 192791 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1483 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 8769020651 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])]), (1, .node 98473 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 373 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 8838307469 2 [(2, .two), (1, .node 181 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 12207607 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 227 2 [(1, .two), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 8963 2 [(1, .two), (1, .node 4481 3 [(7, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_0 : Certified (pairs.drop 0) :=
  small_block pairs 0 10 certs_0 done_10 (by decide +kernel) (by decide +kernel)

theorem primes : Certified pairs := by
  simpa only [List.drop_zero] using done_0

#print axioms primes
end Erdos287.R78.B545
