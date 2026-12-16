from pathlib import Path
from math import isqrt
from fractions import Fraction

def check(ok):
    if not ok:
        raise ValueError("failed certificate")

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def small(N):
    H = [Fraction(0),Fraction(0)]
    for j in range(2,N+1):
        H.append(H[-1]+Fraction(1,j))
    def visit(j,s):
        check(s!=1)
        if s>1 or s+H[j-1]<1:
            return
        for i in (j-1,j-2):
            if i>=2:
                visit(i,s+Fraction(1,i))
    visit(N,Fraction(1,N))

for N in range(2,11):
    small(N)
for N in range(11,59):
    bad=set()
    bad.add(1<<(N.bit_length()-1))
    for p in range(isqrt(N)+1,N+1):
        if not prime(p): continue
        R={0}
        for j in range(1,N//p+1):
            T={(r+pow(j,-1,p))%p for r in R}
            if 0 in T: break
            R.update(T)
        else:
            bad.update(range(p,N+1,p))
    check(N in bad or any(x+1 in bad and 5*x>=2*N for x in bad))
B=58
for p in [29,53,131,293,719,1733,4271,10613,26501,66191,165449,413201]:
    check(prime(p) and prime(2*p+1) and 2*p<=B<5*p-1)
    B=5*p-1
print('base',B)
rows=Path(__file__).with_name('cover.txt').read_text().splitlines()
for row in rows:
    k,n,a=map(int,row.split())
    p=(k<<n)+1
    q=2*p+1
    check(q%3!=0)
    check(n>=1 and 0<k<2**n and p>=29)
    check(pow(a,(p-1)//2,p)==p-1)
    check(pow(2,p,q)==q-1)
    check(2*p<=B<5*p-1)
    B=5*p-1
print(len(rows),'certificates. Inclusive upper limit',B)
print('decimal digits',len(str(B)))

# Require the advertised endpoint even if the input table was truncated.
check(len(rows) == 817)
check(B == 5 * ((652524325 << 1068) + 1) - 1)
