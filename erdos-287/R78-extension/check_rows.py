from pathlib import Path
from ast import literal_eval
import re
if not __debug__:raise RuntimeError('Do not use -O')
root=Path(__file__).parent
s=(root/'Extended.lean').read_text()
rows=literal_eval(re.search(r'def pairs : List Row := (.*)',s)[1])
def tree(xs):
 x=next(xs)
 if x=='two':return 2
 assert x=='node'
 p=int(next(xs));a=int(next(xs));assert next(xs)=='['
 z=1
 while (x:=next(xs))!=']':
  k=int(x);r=tree(xs);assert k>0
  z*=r**k
  assert pow(a,(p-1)//r,p)!=1
 assert p>2 and z==p-1 and pow(a,p-1,p)==1
 return p
def floor(q):
 u=v=1
 for i in range(1,851):u=u*i+1;v*=i
 t=2*q**127
 e=t*u//v
 assert e==t*(850*u+1)//(850*v)
 return e
prev=5481495030379787
assert floor(prev)==int((root/'r78.txt').read_text())
certs={}
for j,c in re.findall(r'private def certs_(\d+) : List Cert := (.*)',s):
 xs=iter(re.findall(r'node|two|\d+|\[|\]',c))
 assert next(xs)=='['
 for k in range(int(j),min(int(j)+6,len(rows))):certs[k]=tree(xs)
 assert next(xs)==']' and next(xs,None)==None
for i,(q,r) in enumerate(rows):
 assert certs[i]==q>prev and r==127
 p=2*q**127+1
 assert p-1<2*prev**127*271828//100000
 assert pow(4,(p-1)//2,p)==1 and pow(4,(p-1)//q,p)!=1
 print(i+2249,q,'OK',flush=True)
 prev=q
e=floor(prev)
assert e==int((root/'lean-end.txt').read_text())>int((root/'r78.txt').read_text())
print('PASS',len(rows),len(str(e)),str(e)[:20])
