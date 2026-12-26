"""Independent Lucas verification over a requested inclusive row interval."""
from ast import literal_eval
from pathlib import Path
import re,sys,subprocess
if not __debug__:raise RuntimeError("Assertions required")
d=Path(__file__).resolve().parent
bases=list(map(int,(d/'bases.txt').read_text().split()))
start,end=map(int,sys.argv[2:4])
assert 2309<=start<=end<=2308+len(bases)
def read(it):
 x=next(it)
 if x=='two':return 2
 assert x=='node'
 p=int(next(it)); a=int(next(it)); assert p>2 and next(it)=='['
 product=1
 while (e:=next(it))!=']':
  r=read(it);assert int(e)>0
  product*=r**int(e)
  assert (p-1)%r==0 and pow(a,(p-1)//r,p)!=1
 assert product==p-1 and pow(a,p-1,p)==1
 return p
first=2309
done=[]
for f in sorted(d.glob('Step*.lean'),key=lambda x:int(x.stem[4:])):
 last=int(f.stem[4:])
 if first>end:break
 if last>=start:
  s=f.read_text()
  rows=literal_eval(re.search(r'def pairs : List Row := (.*)',s)[1])
  assert len(rows)==last-first+1
  cs={}
  for j,v in re.findall(r'private def certs_(\d+) : List Cert := (.*)',s):
   it=iter(re.findall(r'node|two|\d+|\[|\]',v))
   assert next(it)=='['
   for k in range(int(j),min(len(rows),int(j)+6)):
    assert k not in cs
    cs[k]=read(it)
   assert next(it)==']' and next(it,None)==None
  for k,(b,r) in enumerate(rows):
   i=first+k
   prev=8791277186618789 if i==2309 else bases[i-2310]
   assert b==cs[k]==bases[i-2309] and b>prev and r==127
   assert 2*b**r<2*prev**r*271828//100000
   if start<=i<=end:done.append(b)
 first=last+1
assert done==bases[start-2309:end-2308]
with subprocess.Popen([sys.argv[1]],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
 for i,b in enumerate(done,start):
  print(b,file=p.stdin,flush=True)
  assert p.stdout.readline().strip()==f'{b} OK'
  print(i,b,'OK',flush=True)
 p.stdin.close()
 assert p.wait()==0
print('PASS',start,end)
