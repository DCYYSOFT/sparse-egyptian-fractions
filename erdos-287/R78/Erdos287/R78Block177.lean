import Erdos287.R78Fast

-- Reconstructed from batches/177.csv by tools/block.py.
namespace Erdos287.R78.B177
open Erdos287.R9 Erdos287.R77
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def pairs : List Row := [
  (458846039,127),
  (462469991,127),
  (466065671,127),
  (469735067,127),
  (473417897,127),
  (477088571,127),
  (480855887,127),
  (484619699,127),
  (488442707,127),
  (492269279,127),
  (496115057,127),
  (500031359,127),
  (503957087,127),
  (507929549,127),
  (511885001,127),
  (515882579,127),
  (519951401,127),
  (524029577,127),
  (528171719,127),
  (532335911,127),
  (536521589,127),
  (540734837,127),
  (544980017,127),
  (549268469,127),
  (553578911,127),
  (557924729,127),
  (562296851,127),
  (566607389,127),
  (571074821,127),
  (575585627,127),
  (580122029,127),
  (584700671,127),
  (589300109,127),
  (593832191,127),
  (598480889,127),
  (603143081,127),
  (607903937,127),
  (612702719,127),
  (617521211,127),
  (622363139,127),
  (627177521,127),
  (632129489,127),
  (637091177,127),
  (642074501,127),
  (647134997,127),
  (652192487,127),
  (657303989,127),
  (662486171,127)]

def prior : Row := (455308901,127)
def finalPair : Row := (662486171,127)

theorem count : pairs.length = 48 := by decide +kernel

private theorem done_48 : Certified (pairs.drop 48) := by
  intro r hr
  rw [List.drop_eq_nil_of_le count.le] at hr
  contradiction

private def certs_38 : List Cert := [
  .node 617521211 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 61752121 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 347 2 [(1, .two), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 1483 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 622363139 2 [(1, .two), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 431 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 10169 3 [(3, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])],
  .node 627177521 3 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7839719 23 [(1, .two), (1, .node 3919859 2 [(1, .two), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 17981 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])],
  .node 632129489 3 [(4, .two), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])]), (1, .node 261643 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 43607 5 [(1, .two), (1, .node 21803 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 991 6 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 637091177 3 [(3, .two), (1, .node 419 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 190063 5 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 10559 23 [(1, .two), (1, .node 5279 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 642074501 2 [(2, .two), (3, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 44281 7 [(3, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])],
  .node 647134997 2 [(2, .two), (1, .node 161783749 6 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 652192487 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 29645113 15 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 176459 2 [(1, .two), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1063 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 657303989 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 14938727 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 679033 7 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 9431 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 662486171 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 223 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 297079 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 739 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])]]

private theorem done_38 : Certified (pairs.drop 38) :=
  fast_block pairs 38 10 certs_38 done_48 (by decide +kernel) (by decide +kernel)

private def certs_28 : List Cert := [
  .node 571074821 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1241467 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 206911 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 575585627 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (3, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 580122029 2 [(2, .two), (1, .node 145030507 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 24171751 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (3, .node 5 2 [(2, .two)]), (1, .node 3581 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 584700671 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1359769 13 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1069 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 589300109 2 [(2, .two), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 2198881 7 [(5, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 509 2 [(2, .two), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 593832191 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 8483317 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 706943 5 [(1, .two), (1, .node 353471 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2719 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])])])])])])],
  .node 598480889 3 [(3, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2579659 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 429943 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 547 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 603143081 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 76541 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 607903937 3 [(6, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 163 2 [(1, .two), (4, .node 3 2 [(1, .two)])]), (1, .node 3067 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 612702719 13 [(1, .two), (1, .node 383 5 [(1, .two), (1, .node 191 19 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 799873 10 [(7, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2083 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 347 2 [(1, .two), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])]]

private theorem done_28 : Certified (pairs.drop 28) :=
  fast_block pairs 28 10 certs_28 done_38 (by decide +kernel) (by decide +kernel)

private def certs_18 : List Cert := [
  .node 528171719 11 [(1, .two), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2337043 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 389507 2 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 211 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 532335911 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 53233591 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 1774453 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 5099 2 [(1, .two), (1, .node 2549 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 536521589 2 [(2, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 283 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 15289 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 540734837 2 [(2, .two), (1, .node 135183709 2 [(2, .two), (3, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 544980017 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (2, .node 17 3 [(4, .two)]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 549268469 3 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 12763 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 709 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 553578911 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 55357891 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 263609 3 [(3, .two), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 397 5 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 557924729 3 [(3, .two), (1, .node 1061 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 65731 10 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 313 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 562296851 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 11245937 3 [(4, .two), (2, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 4159 3 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 566607389 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 241 7 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 13669 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])]]

private theorem done_18 : Certified (pairs.drop 18) :=
  fast_block pairs 18 10 certs_18 done_28 (by decide +kernel) (by decide +kernel)

private def certs_8 : List Cert := [
  .node 488442707 2 [(1, .two), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 5196199 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 123719 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 8837 2 [(2, .two), (2, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 492269279 13 [(1, .two), (1, .node 246134639 7 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 5350753 5 [(5, .two), (3, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 563 2 [(1, .two), (1, .node 281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 496115057 3 [(4, .two), (2, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 6151 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])],
  .node 500031359 7 [(1, .two), (1, .node 11369 3 [(3, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 21991 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 733 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 503957087 5 [(1, .two), (1, .node 251978543 5 [(1, .two), (1, .node 125989271 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 36947 2 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 507929549 3 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 625529 3 [(3, .two), (1, .node 78191 11 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1117 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])],
  .node 511885001 6 [(3, .two), (4, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 227 2 [(1, .two), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 515882579 2 [(1, .two), (1, .node 17 3 [(4, .two)]), (1, .node 2801 3 [(4, .two), (2, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 5417 3 [(3, .two), (1, .node 677 2 [(2, .two), (2, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 519951401 3 [(3, .two), (2, .node 5 2 [(2, .two)]), (1, .node 743 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 3499 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 524029577 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3137 3 [(6, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]]

private theorem done_8 : Certified (pairs.drop 8) :=
  fast_block pairs 8 10 certs_8 done_18 (by decide +kernel) (by decide +kernel)

private def certs_0 : List Cert := [
  .node 458846039 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 32774717 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2243 2 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 462469991 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 3947 2 [(1, .two), (1, .node 1973 2 [(2, .two), (1, .node 17 3 [(4, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 11717 2 [(2, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])])],
  .node 466065671 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 229589 2 [(2, .two), (1, .node 57397 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 4783 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 797 2 [(2, .two), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 469735067 2 [(1, .two), (1, .node 234867533 2 [(2, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 17377 7 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 181 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 473417897 5 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1049 3 [(3, .two), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 8059 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 79 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 477088571 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1181 7 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 480855887 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1399 13 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 233 3 [(3, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 24551 7 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 491 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 484619699 2 [(1, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 3319313 3 [(4, .two), (1, .node 207457 11 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2161 23 [(4, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])]]

private theorem done_0 : Certified (pairs.drop 0) :=
  fast_block pairs 0 8 certs_0 done_8 (by decide +kernel) (by decide +kernel)

theorem primes : Certified pairs := by
  simpa only [List.drop_zero] using done_0

#print axioms primes
end Erdos287.R78.B177
