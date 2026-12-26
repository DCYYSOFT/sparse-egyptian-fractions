"""Verify the exact target, proof source policy and independent audit output."""
from pathlib import Path
import sys,re
if not __debug__:
    sys.exit("Run without Python optimization")
original = Path("statement.txt").read_text().strip()
assert original.count("3 ≤ max_gap") == 1
inner = original.replace("3 ≤ max_gap","M₀ ≤ s ⟨k - 1, by omega⟩ → 3 ≤ max_gap")
expected = "∃ M₀ : ℕ,\n"+"\n".join("  "+line for line in inner.splitlines())
a = Path("audit.lean").read_text()
s = Path("Statements.lean").read_text()
r = Path("LargeGaps/Reduction.lean").read_text()
assert r.split("def Target : Prop :=\n  ")[1].split("\ntheorem cross")[0].strip() == expected
for x in (a,s):
    assert "example : "+expected+" := large_denominator_gaps\n" in x
one = r.split("def TheoremOne : Prop :=\n  ")[1].split("\ndef Target")[0].strip()
assert "example : "+one+" := consecutive_large_factors\n" in s
print("Both literal statements matched. The only additions to statement.txt are the threshold and the last-index condition.")
modules = {p.stem for p in Path("LargeGaps").glob("*.lean")}
for path in [*Path("LargeGaps").glob("*.lean"),Path("audit.lean"),Path("Statements.lean")]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b",path.read_text()),path
print(len(modules),"modules and both audit sources passed the source scan.")
log=Path(sys.argv[1]).read_text()
assert log.strip().endswith("Unconditional audit passed")
assert "Independent import" in log and "error:" not in log
built=re.findall(r"^Built [0-9]+ (\w+)$",log,re.M)
assert len(built)==len(modules) and set(built)==modules
names=re.findall(r"^#print axioms (.+)$",a,re.M)
assert len(names)==len(set(names))
lines=re.findall(r"^'LargeGaps\.(.+)' depends on axioms: \[(.*)\]$",log,re.M)
assert [n for n,_ in lines]==names
assert {"consecutive_large_factors","large_denominator_gaps"}<=set(names)
for name,axioms in lines:
    assert set(axioms.split(", "))<={"propext","Classical.choice","Quot.sound"},name
print(len(lines),"axiom checks passed. Only propext, Classical.choice and Quot.sound occur.")
