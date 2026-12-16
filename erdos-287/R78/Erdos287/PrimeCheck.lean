import Erdos287.Coverage
import Mathlib.Tactic.Primality.Lucas

namespace Erdos287.R9
open Mathlib.Tactic.Primality

/-- Use core's verified modular exponentiation in the two Lucas tests. -/
def checkLucas (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  p % 2 == 1 && Nat.powMod a ((p - 1) / 2) p == p - 1 &&
    fs.all (fun f => f.1 == 2 || Nat.powMod a ((p - 1) / f.1) p != 1) &&
    (fs.map fun f => f.1 ^ f.2).prod == p - 1

theorem prime_of_check {p a fs} (hf : ∀ f ∈ fs, Nat.Prime f.1) (hc : checkLucas p a fs) :
    Nat.Prime p := prime_of_lucasCheck hf (by simpa only [checkLucas, lucasCheck, powMod_eq_natPowMod] using hc)

inductive Cert
  | two
  | node (p a : Nat) (children : List (Nat × Cert))

def Cert.value : Cert → Nat
  | .two => 2
  | .node p _ _ => p

def checkTree : Nat → Cert → Bool
  | 0, _ => false
  | _+1, .two => true
  | d+1, .node p a fs =>
    fs.all (fun (_, c) => checkTree d c) &&
    checkLucas p a (fs.map (fun (e,c) => (c.value,e)))

theorem checkTree_prime (d : Nat) (c : Cert) (hc : checkTree d c) : Nat.Prime c.value := by
  induction d generalizing c with
  | zero => simp [checkTree] at hc
  | succ d ih =>
    cases c with
    | two => exact Nat.prime_two
    | node p a fs =>
      simp only [checkTree, Bool.and_eq_true, List.all_eq_true] at hc
      apply prime_of_check _ hc.2
      rintro f hf
      obtain ⟨⟨e,c⟩, hmem, rfl⟩ := List.mem_map.mp hf
      exact ih c (hc.1 _ hmem)

/- Read a preorder witness tree: 2 is a leaf, every odd node stores
the prime, a Lucas witness, a factor count, then exponent/child pairs. -/
open Lean Meta Elab Term in
private partial def parseTree (xs : List Nat) : TermElabM (Expr × List Nat) := do
  match xs with
  | 2 :: tail => return (mkConst `Erdos287.R9.Cert.two, tail)
  | p :: a :: k :: tail =>
    let mut rest := tail
    let mut children := #[]
    for _ in [:k] do
      let e :: next := rest | throwError "missing exponent"
      let (child, next) ← parseTree next
      children := children.push (← mkAppM `Prod.mk #[mkNatLit e, child])
      rest := next
    let ty := mkApp2 (mkConst `Prod [.zero,.zero]) (mkConst `Nat) (mkConst `Erdos287.R9.Cert)
    let cs ← mkListLit ty children.toList
    return (mkApp3 (mkConst `Erdos287.R9.Cert.node) (mkNatLit p) (mkNatLit a) cs, rest)
  | _ => throwError "truncated certificate"

open Lean Elab Term in
elab "baseWitnesses%" start:num count:num : term => do
  let mut trees := #[]
  let lines := (include_str "../certificates/prime-witnesses.txt").splitOn "\n"
  for line in (lines.drop start.getNat).take count.getNat do
    if line.isEmpty then continue
    let some xs := (line.splitOn " ").mapM String.toNat? | throwError "invalid numeral"
    let (c, rest) ← parseTree xs
    unless rest.isEmpty do throwError "unused witness data"
    trees := trees.push c
  return ← Meta.mkListLit (mkConst `Erdos287.R9.Cert) trees.toList

set_option maxRecDepth 32000
set_option maxHeartbeats 0


def checkBases : List Row → List Cert → Bool
  | [], [] => true
  | r :: rs, c :: cs => r.1 == c.value && checkTree 64 c && checkBases rs cs
  | _, _ => false

theorem checked_bases {rs cs} (h : checkBases rs cs) :
    ∀ r ∈ rs, Nat.Prime r.1 := by
  induction rs generalizing cs with
  | nil => simp
  | cons r rs ih =>
    cases cs with
    | nil => simp [checkBases] at h
    | cons c cs =>
      simp only [checkBases, Bool.and_eq_true, beq_iff_eq] at h
      exact List.forall_mem_cons.mpr ⟨h.1.1 ▸ checkTree_prime 64 c h.1.2, ih h.2⟩

/-- A Lucas witness for P = 2q^r+1. For these primes, -4 is a
quadratic nonresidue whose square still detects the odd prime factor. -/
def topCheck (r : Row) : Bool :=
  let p := threshold r + 1
  checkLucas p (p-4) [(2,1),r]

theorem top_prime_of_check (r : Row) (hq : Nat.Prime r.1) (hc : topCheck r) :
    Nat.Prime (threshold r + 1) := by
  apply prime_of_check _ hc
  simp [hq, Nat.prime_two]

def PrimePair (r : Row) : Prop := Nat.Prime r.1 ∧ Nat.Prime (threshold r+1)

def PrimeSuffix (n : ℕ) : Prop := ∀ r ∈ rows.drop n, PrimePair r

theorem prime_block (n k : ℕ) (cs : List Cert) (tail : PrimeSuffix (n+k))
    (bases : checkBases ((rows.drop n).take k) cs)
    (tops : ((rows.drop n).take k).all topCheck) : PrimeSuffix n := by
  intro r hr
  rw [← List.take_append_drop k (rows.drop n), List.mem_append] at hr
  rcases hr with hr | hr
  · have hp := checked_bases bases r hr
    exact ⟨hp, top_prime_of_check r hp (List.all_eq_true.mp tops r hr)⟩
  · apply tail r
    simpa [List.drop_drop, Nat.add_comm] using hr

end Erdos287.R9
