import Erdos287.R78Small

-- Reconstructed from batches/385.csv by tools/block.py.
namespace Erdos287.R78.B385
open Erdos287.R9 Erdos287.R77
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def pairs : List Row := [
  (2340638621,127),
  (2359138829,127),
  (2377682129,127),
  (2396419079,127),
  (2415355457,127),
  (2434445759,127),
  (2453652497,127),
  (2472949001,127),
  (2492353499,127),
  (2512021997,127),
  (2531850047,127),
  (2551805339,127),
  (2571932171,127),
  (2592247169,127),
  (2612688077,127),
  (2633330081,127),
  (2654068397,127),
  (2675007707,127),
  (2696055077,127),
  (2717311211,127),
  (2738762021,127),
  (2760391547,127),
  (2782180601,127),
  (2804159819,127),
  (2826255401,127),
  (2848594421,127),
  (2871082397,127),
  (2893736327,127),
  (2916582857,127),
  (2939596997,127),
  (2962816541,127),
  (2986174379,127),
  (3009772061,127),
  (3033554549,127),
  (3057531677,127),
  (3081604451,127),
  (3105862349,127),
  (3130304237,127),
  (3155040971,127),
  (3179955017,127),
  (3205069079,127),
  (3230352161,127),
  (3255876269,127),
  (3281510861,127),
  (3307342037,127),
  (3333450539,127),
  (3359801117,127),
  (3386353637,127),
  (3413066537,127),
  (3439949657,127),
  (3467117201,127),
  (3494492009,127),
  (3522077087,127),
  (3549901961,127),
  (3577935869,127),
  (3606210281,127),
  (3634707281,127),
  (3663429047,127),
  (3692323571,127),
  (3721416371,127),
  (3750826169,127),
  (3780272747,127),
  (3810142331,127),
  (3840188927,127),
  (3870535811,127),
  (3900955001,127),
  (3931772711,127),
  (3962801501,127),
  (3994103357,127),
  (4025629661,127),
  (4057374197,127),
  (4089430109,127),
  (4121756657,127),
  (4154311739,127),
  (4187126477,127),
  (4220089997,127),
  (4253288957,127),
  (4286742401,127),
  (4320573167,127),
  (4354722677,127)]

def prior : Row := (2322287267,127)
def finalPair : Row := (4354722677,127)

theorem count : pairs.length = 80 := by decide +kernel

private theorem done_80 : Certified (pairs.drop 80) := by
  intro r hr
  rw [List.drop_eq_nil_of_le count.le] at hr
  contradiction

private def certs_70 : List Cert := [
  .node 4057374197 2 [(2, .two), (1, .node 1014343549 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 181 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 467009 3 [(6, .two), (1, .node 7297 5 [(7, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 4089430109 2 [(2, .two), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 3772537 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 157189 10 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13099 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 4121756657 3 [(4, .two), (1, .node 719 11 [(1, .two), (1, .node 359 7 [(1, .two), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])]), (1, .node 358289 6 [(4, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 457 13 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 4154311739 2 [(1, .two), (1, .node 2077155869 2 [(2, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 16751257 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 41057 3 [(5, .two), (1, .node 1283 2 [(1, .two), (1, .node 641 3 [(7, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 4187126477 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 63353 3 [(3, .two), (1, .node 7919 7 [(1, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 4220089997 2 [(2, .two), (1, .node 17 3 [(4, .two)]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 850139 2 [(1, .two), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3347 2 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 239 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)])])])])],
  .node 4253288957 3 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 8935481 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 7703 5 [(1, .two), (1, .node 3851 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 4286742401 3 [(7, .two), (2, .node 5 2 [(2, .two)]), (1, .node 1339607 5 [(1, .two), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 5113 19 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 4320573167 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23739413 2 [(2, .two), (1, .node 17 3 [(4, .two)]), (1, .node 349109 2 [(2, .two), (1, .node 87277 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1039 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])])],
  .node 4354722677 2 [(2, .two), (1, .node 313 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1283 2 [(1, .two), (1, .node 641 3 [(7, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 2711 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])]]

private theorem done_70 : Certified (pairs.drop 70) :=
  small_block pairs 70 10 certs_70 done_80 (by decide +kernel) (by decide +kernel)

private def certs_60 : List Cert := [
  .node 3750826169 3 [(3, .two), (1, .node 468853271 34 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 18913 7 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 3780272747 2 [(1, .two), (1, .node 23627 2 [(1, .two), (1, .node 11813 2 [(2, .two), (1, .node 2953 13 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 79999 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 199 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 3810142331 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 381014233 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 223 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 71191 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 3840188927 7 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13997 2 [(2, .two), (1, .node 3499 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])]), (1, .node 19597 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 3870535811 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 541 2 [(2, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 715441 7 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 271 6 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 3900955001 3 [(3, .two), (4, .node 5 2 [(2, .two)]), (1, .node 780191 11 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 1279 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 3931772711 17 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 4799 7 [(1, .two), (1, .node 2399 11 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])])])]), (1, .node 81929 3 [(3, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 3962801501 2 [(2, .two), (3, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 8513 5 [(6, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])],
  .node 3994103357 2 [(2, .two), (1, .node 19433 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 347 2 [(1, .two), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])]), (1, .node 51383 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 1117 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 4025629661 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 487 3 [(1, .two), (5, .node 3 2 [(1, .two)])]), (1, .node 31793 3 [(4, .two), (1, .node 1987 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 331 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])]]

private theorem done_60 : Certified (pairs.drop 60) :=
  small_block pairs 60 10 certs_60 done_70 (by decide +kernel) (by decide +kernel)

private def certs_50 : List Cert := [
  .node 3467117201 3 [(4, .two), (2, .node 5 2 [(2, .two)]), (1, .node 8667793 10 [(4, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 8599 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1433 3 [(3, .two), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])],
  .node 3494492009 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 76379 2 [(1, .two), (1, .node 38189 2 [(2, .two), (1, .node 9547 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 3522077087 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2129 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 2593 7 [(5, .two), (4, .node 3 2 [(1, .two)])])],
  .node 3549901961 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 8067959 7 [(1, .two), (1, .node 4033979 2 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 155153 3 [(4, .two), (1, .node 9697 10 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])])])])])],
  .node 3577935869 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 68806459 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 14759 17 [(1, .two), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 157 5 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 3606210281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 90155257 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1049 3 [(3, .two), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 3581 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 3634707281 6 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 45433841 3 [(4, .two), (1, .node 5 2 [(2, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])]), (1, .node 5623 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 937 5 [(3, .two), (2, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 3663429047 5 [(1, .two), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])]), (1, .node 105277 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 283 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 3692323571 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (2, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 15361 7 [(10, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])],
  .node 3721416371 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 53163091 2 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 20369 3 [(4, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])]]

private theorem done_50 : Certified (pairs.drop 50) :=
  small_block pairs 50 10 certs_50 done_60 (by decide +kernel) (by decide +kernel)

private def certs_40 : List Cert := [
  .node 3205069079 7 [(1, .two), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 22570909 14 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1880909 2 [(2, .two), (1, .node 470227 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 719 11 [(1, .two), (1, .node 359 7 [(1, .two), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])])])])],
  .node 3230352161 3 [(5, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 2884243 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 480707 2 [(1, .two), (1, .node 240353 3 [(5, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])])],
  .node 3255876269 2 [(2, .two), (1, .node 813969067 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1777 5 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 76343 5 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 3281510861 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])]), (1, .node 379 2 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 3307342037 2 [(2, .two), (1, .node 3371 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 337 10 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 245279 11 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 11149 10 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 929 3 [(5, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 3333450539 2 [(1, .two), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 188693 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 293 2 [(2, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 3359801117 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 609101 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 6091 7 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 3386353637 2 [(2, .two), (1, .node 846588409 11 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 35274517 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 2939543 5 [(1, .two), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 163 2 [(1, .two), (4, .node 3 2 [(1, .two)])])])])])],
  .node 3413066537 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 38784847 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 6464141 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 323207 5 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 401 3 [(4, .two), (2, .node 5 2 [(2, .two)])])])])])],
  .node 3439949657 3 [(3, .two), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 273359 7 [(1, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 4409 3 [(3, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_40 : Certified (pairs.drop 40) :=
  small_block pairs 40 10 certs_40 done_50 (by decide +kernel) (by decide +kernel)

private def certs_30 : List Cert := [
  .node 2962816541 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 148140827 2 [(1, .two), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 743 5 [(1, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 761 6 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 2986174379 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 2719 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])])]), (1, .node 49921 23 [(8, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])],
  .node 3009772061 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 587 2 [(1, .two), (1, .node 293 2 [(2, .two), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 256369 31 [(4, .two), (1, .node 3 2 [(1, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])])])],
  .node 3033554549 2 [(2, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 32973419 2 [(1, .two), (1, .node 1409 3 [(7, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 11701 6 [(2, .two), (2, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 3057531677 2 [(2, .two), (1, .node 764382919 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 9799781 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 489989 2 [(2, .two), (1, .node 122497 15 [(7, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])],
  .node 3081604451 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 227 2 [(1, .two), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 15971 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 1597 11 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 3105862349 2 [(2, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 25047277 6 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 151 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])]), (1, .node 601 7 [(3, .two), (1, .node 3 2 [(1, .two)]), (2, .node 5 2 [(2, .two)])])])],
  .node 3130304237 2 [(2, .two), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 313 10 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 1367 5 [(1, .two), (1, .node 683 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])],
  .node 3155040971 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])]), (1, .node 2894533 7 [(2, .two), (1, .node 3 2 [(1, .two)]), (2, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 251 6 [(1, .two), (3, .node 5 2 [(2, .two)])])])],
  .node 3179955017 3 [(3, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1723 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 32957 12 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_30 : Certified (pairs.drop 30) :=
  small_block pairs 30 10 certs_30 done_40 (by decide +kernel) (by decide +kernel)

private def certs_20 : List Cert := [
  .node 2738762021 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 97 5 [(5, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 32831 13 [(1, .two), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 2760391547 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 1301 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 96443 2 [(1, .two), (1, .node 48221 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 2411 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 241 7 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])],
  .node 2782180601 11 [(3, .two), (2, .node 5 2 [(2, .two)]), (1, .node 919 7 [(1, .two), (3, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 15137 3 [(5, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 2804159819 2 [(1, .two), (1, .node 21701 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])]), (1, .node 64609 35 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 673 5 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 2826255401 11 [(3, .two), (2, .node 5 2 [(2, .two)]), (1, .node 839 11 [(1, .two), (1, .node 419 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])])])]), (1, .node 16843 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 401 3 [(4, .two), (2, .node 5 2 [(2, .two)])])])],
  .node 2848594421 17 [(2, .two), (1, .node 5 2 [(2, .two)]), (4, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])]), (1, .node 433 5 [(4, .two), (3, .node 3 2 [(1, .two)])])],
  .node 2871082397 3 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 127 3 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 173 2 [(2, .two), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 359 7 [(1, .two), (1, .node 179 2 [(1, .two), (1, .node 89 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 2893736327 5 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 2368033 5 [(5, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)]), (1, .node 1451 2 [(1, .two), (2, .node 5 2 [(2, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 2916582857 3 [(3, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 167 5 [(1, .two), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 198461 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 9923 2 [(1, .two), (2, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 2939596997 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 73 5 [(3, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 1438159 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 281 3 [(3, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 853 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 71 7 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_20 : Certified (pairs.drop 20) :=
  small_block pairs 20 10 certs_20 done_30 (by decide +kernel) (by decide +kernel)

private def certs_10 : List Cert := [
  .node 2531850047 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 3968417 3 [(5, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 2551805339 2 [(1, .two), (1, .node 1275902669 2 [(2, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 107 2 [(1, .two), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 156899 2 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 1601 3 [(6, .two), (2, .node 5 2 [(2, .two)])])])])],
  .node 2571932171 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 131 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 181 2 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 10847 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 17 3 [(4, .two)]), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 2592247169 3 [(7, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 149 2 [(2, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 19417 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 809 3 [(3, .two), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])])])],
  .node 2612688077 2 [(2, .two), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 13897277 2 [(2, .two), (1, .node 307 5 [(1, .two), (2, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 11317 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])],
  .node 2633330081 11 [(5, .two), (1, .node 5 2 [(2, .two)]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 331 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 2617 5 [(3, .two), (1, .node 3 2 [(1, .two)]), (1, .node 109 6 [(2, .two), (3, .node 3 2 [(1, .two)])])])],
  .node 2654068397 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 223 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 425059 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 70843 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11807 5 [(1, .two), (1, .node 5903 5 [(1, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 227 2 [(1, .two), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])])])],
  .node 2675007707 2 [(1, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 27295997 3 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])],
  .node 2696055077 3 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 67 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 103 5 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 17 3 [(4, .two)])]), (1, .node 683 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])],
  .node 2717311211 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 3701 2 [(2, .two), (2, .node 5 2 [(2, .two)]), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])]), (1, .node 73421 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 3671 13 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 367 6 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 61 2 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])])])])])]]

private theorem done_10 : Certified (pairs.drop 10) :=
  small_block pairs 10 10 certs_10 done_20 (by decide +kernel) (by decide +kernel)

private def certs_0 : List Cert := [
  .node 2340638621 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 117031931 6 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 167 5 [(1, .two), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 70079 7 [(1, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 947 2 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])])])],
  .node 2359138829 2 [(2, .two), (1, .node 197 2 [(2, .two), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2993831 11 [(1, .two), (1, .node 5 2 [(2, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 2251 7 [(1, .two), (2, .node 3 2 [(1, .two)]), (3, .node 5 2 [(2, .two)])])])],
  .node 2377682129 3 [(4, .two), (1, .node 137 3 [(3, .two), (1, .node 17 3 [(4, .two)])]), (1, .node 607 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 101 2 [(2, .two), (2, .node 5 2 [(2, .two)])])]), (1, .node 1787 2 [(1, .two), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 47 5 [(1, .two), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 2396419079 13 [(1, .two), (1, .node 4973 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 113 3 [(4, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 240943 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 3089 3 [(4, .two), (1, .node 193 5 [(6, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 2415355457 3 [(6, .two), (1, .node 3989 2 [(2, .two), (1, .node 997 7 [(2, .two), (1, .node 3 2 [(1, .two)]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])]), (1, .node 9461 3 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 43 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])])],
  .node 2434445759 7 [(1, .two), (1, .node 491 2 [(1, .two), (1, .node 5 2 [(2, .two)]), (2, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 2479069 6 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 68863 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])]), (1, .node 499 7 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 83 2 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 2453652497 3 [(4, .two), (1, .node 153353281 41 [(6, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 31 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)])]), (1, .node 5153 5 [(5, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])],
  .node 2472949001 3 [(3, .two), (3, .node 5 2 [(2, .two)]), (1, .node 139 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 23 5 [(1, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])]), (1, .node 17791 3 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 593 3 [(4, .two), (1, .node 37 2 [(2, .two), (2, .node 3 2 [(1, .two)])])])])],
  .node 2492353499 2 [(1, .two), (1, .node 1246176749 2 [(2, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])]), (1, .node 10742903 5 [(1, .two), (1, .node 41 6 [(3, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 131011 2 [(1, .two), (1, .node 3 2 [(1, .two)]), (1, .node 5 2 [(2, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 397 5 [(2, .two), (2, .node 3 2 [(1, .two)]), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])])])])])])],
  .node 2512021997 2 [(2, .two), (1, .node 11 2 [(1, .two), (1, .node 5 2 [(2, .two)])]), (1, .node 19 2 [(1, .two), (2, .node 3 2 [(1, .two)])]), (1, .node 59 2 [(1, .two), (1, .node 29 2 [(2, .two), (1, .node 7 3 [(1, .two), (1, .node 3 2 [(1, .two)])])])]), (1, .node 50929 11 [(4, .two), (1, .node 3 2 [(1, .two)]), (1, .node 1061 2 [(2, .two), (1, .node 5 2 [(2, .two)]), (1, .node 53 2 [(2, .two), (1, .node 13 2 [(2, .two), (1, .node 3 2 [(1, .two)])])])])])]]

private theorem done_0 : Certified (pairs.drop 0) :=
  small_block pairs 0 10 certs_0 done_10 (by decide +kernel) (by decide +kernel)

theorem primes : Certified pairs := by
  simpa only [List.drop_zero] using done_0

#print axioms primes
end Erdos287.R78.B385
