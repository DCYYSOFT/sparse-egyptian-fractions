"""Check the two formulations, the sources, and both independent imports."""
import argparse, hashlib, re
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run without Python optimization')
parser = argparse.ArgumentParser()
parser.add_argument('log', type=Path)
parser.add_argument('--base',type=Path,default=Path('../large-denominator-gaps'))
args = parser.parse_args()
s = Path('Explicit/Statement.lean').read_text()
v = Path('Verify.lean').read_text()
a = Path('audit.lean').read_text()
original = Path('statement.txt').read_text().strip()
assert original == (args.base/'statement.txt').read_text().strip()
assert original.count('3 ≤ max_gap') == 1
def indent(text):
    return '\n'.join('  '+line for line in text.splitlines())
def goal(bound):
    return indent(original.replace('3 ≤ max_gap',bound+' ≤ s ⟨k - 1, by omega⟩ → 3 ≤ max_gap'))
assert s.split('def Goal : Prop :=\n')[1].split('\n\nend')[0] == goal('M₀')
assert v.split('theorem exact_statement :\n')[1].split(' :=\n  by')[0] == goal('bound')
assert '''def labels : ℕ := 2 ^ 2800000
def dimension : ℕ := 26 * labels
def height (h : ℕ) : ℝ := (h:ℝ) ^ (10000 * h ^ 2)
def onset (h : ℕ) : ℕ := ⌈Real.exp (height h)⌉₊
def M₀ : ℕ := onset dimension''' in s
assert '''def h : ℕ := 26 * 2^2800000
noncomputable def bound : ℕ := ⌈Real.exp ((h:ℝ)^(10000*h^2))⌉₊''' in v
assert v.startswith('import Explicit.Conclusion\n') and v.count('import ')==1
print('Both targets match the original text after indentation and insertion of the inclusive threshold.')
src = {}
for line in Path('verification/sources.sha256').read_text().splitlines():
    digest, path = line.split('  ')
    key = path[:-5].replace('/','.')
    src[key] = Path(path) if key.startswith('Explicit.') else args.base/path
    assert hashlib.sha256(src[key].read_bytes()).hexdigest()==digest,key
assert {p for p in src.values() if p.parent==Path('Explicit')}==set(Path('Explicit').glob('*.lean'))
for path in [*src.values(),Path('audit.lean'),Path('Verify.lean')]:
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx|skipKernel)\b',path.read_text()),path
print(len(src),'source hashes and source scan passed.')
log = args.log.read_text()
assert log.strip().endswith('Unconditional audit passed') and 'error:' not in log
built = re.findall(r'^Built (\d+) (\S+)$',log,re.M)
assert [int(i) for i,k in built]==list(range(1,len(src)+1))
assert {k for i,k in built}==set(src)
print(len(built),'modules built in the replay.')
def check(text,source):
    reports = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",text,re.M)
    expected = re.findall(r'^#print axioms (\S+)$',source,re.M)
    assert len(reports)==len(expected)==len(set(x for x,_ in reports))
    for name,(actual,ax) in zip(expected,reports):
        assert actual==name or actual.endswith('.'+name),(name,actual)
        if ax:
            assert set(ax.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
    return {x for x,_ in reports}
before,after = log.split('Independent import audit.lean\n')
assert check(before.split('Independent import Verify.lean\n')[1],v)=={'Explicit.explicit_gap','Verification.exact_statement'}
names = check(after,a)
assert 'Explicit.explicit_gap' in names
print('Both final statements and',len(names),'distinct audited declarations passed the axiom check.')
