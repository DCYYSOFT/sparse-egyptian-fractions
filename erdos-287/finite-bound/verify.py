"""Independent integer replay of the extra certificate and all reported floors.
The proofs in Erdos287/ do not import this file, its logs, or any computed output.
"""
from pathlib import Path
from math import isqrt, gcd
from hashlib import sha256
from fractions import Fraction
import json
import re

if not __debug__:
    raise RuntimeError("run with assertions enabled")
root = Path(__file__).resolve().parent
sha = lambda s: sha256(s).hexdigest()

original = (root/"R9-SHA256SUMS").read_text().splitlines()
assert len(original) == 21
for line in original:
    digest, name = line.split("  ", 1)
    assert sha((root/name).read_bytes()) == digest, name
print("Original R9 inputs matched:",len(original))
manifest = json.loads((root/"lake-manifest.json").read_text())
assert [pkg["rev"] for pkg in manifest["packages"] if pkg["name"]=="mathlib"] == ["fc4f59e577feb1a4956671bc04ac18aaaf8cd842"]
assert (root/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.36.0"
leanfiles = sorted((root/"Erdos287").glob("*.lean"))
assert len(leanfiles)==20
bad = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe)\b")
for path in leanfiles:
    assert not bad.search(path.read_text()),path
print("Source scan passed for 20 Lean modules")

Q = 116946569
q = 117348821
T,W = 2*Q**127,2*q**127
P = W+1
assert 3*T <= 2*W and W <= 2*T
assert all(q%d for d in range(2,isqrt(q)+1))
assert q-1 == 2**2 * 5 * 179 * 32779
# Independently of the Lucas test in Lean, every prime divisor of P has
# an element 4 of order q^127, so it exceeds the square root of P.
x = pow(4,q**126,P)
assert pow(x,q,P)==1 and gcd(x-1,P)==1 and (q**127+1)**2>P
assert pow(P-4,(P-1)//2,P)==P-1 and pow(P-4,(P-1)//q,P)!=1
assert q>137 and sum(60//j for j in range(1,6))==137
print("q prime and order checks passed, q =",q)
print("W+1 decimal digits, bit length, SHA256 of decimal:",len(str(P)),P.bit_length(),sha(str(P).encode()))
print("Power placements 3T <= 2W and W <= 2T passed")

def direct_floor(t,x,n=550):
    # Direct series at x, separate from Lean's half-argument square.
    s = u = Fraction(1)
    for j in range(1,n+1):
        u *= x/j
        s += u
    assert 0<x<2 and 2*x<n+2
    lo,hi=t*s,t*(s+2*u*x/(n+1))
    assert lo//1 == hi//1
    return lo//1

B=direct_floor(T,Fraction(1))
U=direct_floor(T,Fraction(40157,40000))
V=direct_floor(W,Fraction(1))
assert W<=B<B+1<=U<2*W<V
assert 3932712900*B < 10**12*(U-B) < 3932712901*B
assert 5466*B < 10000*(V-B) < 5467*B
assert str(U) in (root/"Erdos287/ExtensionEndpoint.lean").read_text()
assert str(V) in (root/"Erdos287/ExtensionAudit.lean").read_text()
for name,n in [("B",B),("U",U),("V",V),("U-B",U-B),("V-B",V-B)]:
    print(name,"=",n)
    print(name,"decimal SHA256",sha(str(n).encode()))
print("All comparisons and floor replays passed")
