import re,math
from pathlib import Path
from ast import literal_eval
if not __debug__:raise RuntimeError
root=Path(__file__).resolve().parent
q=8791277186618789
prev=int((root.parent/'lean-end.txt').read_text())
seen=[]
bases=list(map(int,(root/'bases.txt').read_text().split()))
old='Extended'
for f in sorted(root.glob('Step*.lean')):
 last=int(f.stem[4:])
 s=f.read_text()
 assert s.startswith('import '+old+'\n')
 rows=literal_eval(re.search(r'def pairs : List Row := (.*)',s)[1])
 for b,r in rows:
  assert q<b and r==127 and 2*b**127<2*q**127*271828//100000
  seen.append(b);q=b
 assert last==2308+len(seen) and bases[:len(seen)]==seen
 n=int(re.search(r'floor_eq finalPair (\d+)',s)[1])
 u=v=1
 for j in range(1,n+1):u=u*j+1;v*=j
 t=2*q**127
 e=int(f.with_suffix('.txt').read_text())
 assert prev<e==t*u//v==t*(n*u+1)//(n*v)
 assert f'def finalPair : Row := ({q},127)' in s
 assert f'exactEnd finalPair = {e} := by' in s
 audit=(root/f'Audit{last}.lean').read_text()
 assert f'≤ {e} →' in audit
 log=f.with_suffix('.log').read_text()
 assert log.count('depends on axioms: [propext, Classical.choice, Quot.sound]')==5
 assert f'⌊2 * {q} ^ 127 * Real.exp 1⌋₊' in log
 print(last,q,len(str(e)),str(e)[:20],f'{e/prev:.7g}')
 prev=e;old=f.stem
assert seen==bases
