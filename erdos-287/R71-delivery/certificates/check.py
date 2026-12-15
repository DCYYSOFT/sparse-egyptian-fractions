"""Independent rational calculation from lengths. Python 3.10+ with checks enabled."""
import csv,sys
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import factorial,gcd
from hashlib import sha256
from decimal import Decimal,getcontext
if not __debug__:
    raise SystemExit("Do not use -O")
root=Path(__file__).resolve().parents[1]
data=list(csv.DictReader((root/'certificates/extrema.csv').open()))
assert len(data)==94 and len({d['id'] for d in data})==94
def compare(row,values):
    items=[x for x in data if x['id'][0]==row]
    assert len(items)==len(values)
    assert {i['label']:F(i['maximum']) for i in items}==values
    for i in items:
        print(i['id'],i['label'],i['maximum'])
    print(row, len(items),"exact maxima agree")
def run(name,b,bs,d,B,z,c,bits,hfrac,T):
    b,bs,d,B,z,c,hfrac=map(F,(b,bs,d,B,z,c,hfrac))
    th=2*d
    tau=F(1,20_000_000_000)
    r=F(7,64)
    tests={}
    def pay(key,value):
        tests[key]=max(value,tests.get(key,-100))
    for theta in (F(0),th):
        left=F(1,2)-theta-tau
        for xi in (left,b):
            sigma=z+c*(xi-left)
            pay('grouping upper',sigma-F(1,3))
            pay('grouping smooth',F(1,4)-sigma)
            assert B==F('.25')
            pay('grouping merge',F(2,7)-sigma)
            pay('total main',theta+xi-F('.55'))
            s0=sigma-3*theta-tau
            for rho,m in product((xi-s0,b-s0),(sigma,theta+xi)):
                s=xi-rho
                l=theta+2*rho
                base=5*theta+4*rho+s-1-m
                pay('I diag',(3*theta+s-m)/2)
                pay('I zero',(5*theta+2*rho+s-3*m)/4)
                pay('I regular4',base)
                pay('I exceptional4',base+2*r*(2*xi-F(31,16)*l))
                pay('I switched length',2*rho+s+m-1-F(375,512)*l)
                pay('I Q<R',theta-rho)
                pay('I Q2R2S',2*theta+2*rho+s-1)
                pay('I Q2S',2*theta+s-m)
                pay('I Qx',theta+1-xi-2*m)
                pay('I C',F('.24')-s+theta/2)
                pay('I length small',F('.29')-F(375,512)*l)
            for nu in (1-3*sigma,B):
                for rho in (xi-nu+tau,b-nu+tau):
                    s=xi-rho
                    j=nu-s
                    pay('II natural diag',3*theta+rho-s/2+nu-F(1,2))
                    pay('II natural spectral',5*theta/2+rho/2+5*nu/4-F(1,2)+r*(rho-theta/2))
                    pay('II enlarged diag2',6*theta+2*j-nu)
                    pay('II enlarged spectral2',5*theta+j+nu/2-rho+2*r*(rho-theta/2))
                    pay('II Q4/S',4*theta-s)
                    pay('II Q4R2V',4*theta+2*rho+nu-1)
                    pay('II C',F('.2')-rho+theta/2)
                    pay('II S',F(1,26)-s)
                    pay('II V',F(1,15)-nu)
                    pay('II M',nu-F('.26'))
                    pay('II R1',rho+3*(theta+nu)/2-1+tau)
                    pay('II R2',rho+s-1+tau)
                    pay('II mixed',s+theta+rho-F('.56'))
    L=F(6931,10000)*bits
    u=F(1,100000);eta=F(1,10**7)
    eps=(1-hfrac)/2
    A=(1+u)/((1-u)*(1-eta))
    C=(2/bs+F(3,10000)+u)*(1+u)*(1+eta)/((1-u)**2*(1-eta)**2)
    ratio=26*A/T+C
    assert bs+4*d*d < b and 0 < d < F('.001') and F(1,2)<bs-F(1,10**7)<F(3,4)
    assert (hfrac/(eps*L))**2 < eta/5 and 4*hfrac/L < eps
    assert hfrac*d*L > T and ratio < F(26,7)
    for key,v in tests.items():

        assert v < 0 and (v<=-tau or key=='I diag')
    assert tests['I diag']==-tau/2
    assert (F('1.5')*(b+z)+7*d-F('1.25')+2*tau)==tests['II natural diag']
    compare('A' if name=='paper26' else 'B',tests)
if __name__=='__main__':
    run('paper26','0.54','0.5399',F(1,3200),'.25','.2917','.22',16_000_000,'.9',3100)
    run('new26','.5417','.541698','.000524','.25','.28910',F(1,3),3_350_000,'.99',1204)


def classical():
    b=F('.5384'); bs=F('.53835'); d=F('1e-6'); tau=F('1e-7')
    assert bs+4*d*d<b and 4*(bs-F('1e-7'))>2
    top={}
    def pay(key,value,allow):
        top[key]=max(value,top.get(key,-100))
        assert value<=F(allow),(key,value,allow)
    for t in (F(0),2*d):
        left=F(1,2)-t-tau
        for x in (left,b):
            g=F('.2917')+F('.416')*(x-left)
            assert F(7,24)<g<F(4,13)
            for m,r in product((g,t+x),(x-g+3*t+tau,b-g+3*t+tau)):
                s=x-r
                assert 2*r+s+m-1-(t+2*r)<F('-.1') and s-t/2>F('.24')
                assert t<r and 2*t+s-m<=-tau and 1+t-x-2*m<F('-.08')
                pay('I diag',(3*t+s-m)/2,-tau/2)
                pay('I term1',4*t+4*r+2*s-2,'-.46')
                pay('I term2',5*t+4*r+s-1-m,'-.051')
                pay('I term3',4*t+3*r+2*s-1-m,'-.000136')
                pay('I term4',5*t+2*r+s-3*m,'-.128')
            for v in (1-3*g,F('.25')):
                for r in (x-v+tau,b-v+tau):
                    s=x-r; j=v-s
                    assert 4*t-s<F('-.076') and 4*t+2*r+v-1<F('-.000165')
                    assert r+3*(t+v)/2<1-tau and r+s<1-tau and s>F(1,26) and v>F(1,13) and r-t/2>F('.2')
                    pay('II natural1',3*t+r-s/2+v-F('.5'),'-.00008')
                    pay('II natural2',5*t/2+r/2+5*v/4-F('.5'),'-.043')
                    pay('II natural3',17*t/8+3*r/4+v-F('.5'),'-.0336')
                    pay('II enlarged1',6*t+2*j-v,'-.048')
                    pay('II enlarged2',5*t+j+v/2-r,'-.124')
                    pay('II enlarged3',17*t/4+j-r/2,'-.105')
    compare('C',top)
classical()

from fractions import Fraction as Q
getcontext().prec = 34
def dec(q):
    return Decimal(q.numerator)/Decimal(q.denominator)
D=Q('.000524')
B=Q('.5417')
BS=Q('.541698')
tau=Q('5e-11')
ax=Q('1e-18')
bx=Q('1e-23')
r=Q(7,64)
alpha=Q(1,16)
out={}
def save(name,v):
    out[name]=max(v,out.get(name,-99))
def box(T,Z,m,V,R,S,branch):
    K=V-S
    if branch=='I':
        H=T+R+S-m
        assert H>=0
        U,Lv,W,C,Ld=T,2*R,R+H,S,1-m
        norm=R+H-T/2
        pref=1+T+m-2*R-S
        det=T+S+1-m+R+H
        target=Q(1)
    else:
        H=2*T+2*R+S-m if branch=='N' else 2*T
        U,Lv,W,C,Ld=T+2*V,T,K+V+H,R+V,R
        norm=-T+V+H
        pref=2*T+K+m+1-2*R-2*S
        det=K+2*T+2*R+2*V+H
        target=m+2*V-S
        save('II H maximum over S with cutoff',2*T+H-S+4*ax)
        save('II small phase',2*(T+R+S)-2*m-V)
        save('II Q4/S',4*T-S)
        assert m>=Q('.75') and V>=Q(1,15) and S>Q(1,26)
    level=U+Lv
    poisson=Lv+C-Ld
    maxP=max(poisson,0)
    save(branch+' trace length',maxP-level)
    save(branch+' trace small argument',Q('.24')+U/2-C)
    save(branch+' frequency length',W-level)
    diag=(pref+det)/2-target
    zero=(pref+norm+Ld+(U+W)/2)/2-target
    reg=(pref+norm+Ld+U+(Lv+poisson)/2)/2-target
    if branch=='I':
        gain=2*C+Lv-(2-alpha)*level
        save('I switch',maxP-Q(375,512)*level)
        save('I H*Q/R',H+T-R+5*ax)
        assert 2*diag==3*T+S-m
        assert 4*zero==5*T+2*R+S-3*m
        assert 4*reg==5*T+4*R+S-1-m
    else:
        gain=2*C-U
        assert zero<=reg
        assert 2*diag==4*T+2*K+H-V
        assert 2*reg==3*T+K+V/2+H-R
    exc=reg+r*gain/2
    for name,val in (('diagonal',diag),('zero',zero),('regular',reg),('exceptional',exc)):
        save(branch+' '+name,val)
        assert val+1000*ax<=-tau/4
    if branch=='N':
        save('II extra sqrtQ',diag+T/2)
        if T==2*D and R==B-V+tau and V==1-3*(Q('.2891')+(Z-Q('.5')+T+tau)/3):
            assert diag==-Q('.0001319999')
            assert diag+T/2==Q('.0003920001')
for T in (Q(0),2*D):
    left=Q('.5')-T-tau
    for Z in (left,B):
        sigma=Q('.2891')+(Z-left)/3
        assert Q(2,7)<=sigma<Q(1,3)
        s0=sigma-3*T-tau
        for m,R in product((sigma,T+Z),(Z-s0,B-s0)):
            box(T,Z,m,1-m,R,Z-R,'I')
        for V in (1-3*sigma,Q(1,4)):
            for R,br in product((Z-V+tau,B-V+tau),('N','E')):
                box(T,Z,1-V,V,R,Z-R,br)
compare('D',out)
d=2*r*(2-alpha)
D0=4-2*d
coefs=[2*(14-7*d)+4*D0,4+4*r-2*d+Q(2,3)*D0,3-2*d+D0,1+Q(2,3)*D0]
assert [z*256 for z in coefs]==[8877,1457,1358,794]
print('necessary inequality slack',dec(794-8877*D-1457*B-1358*tau))
assert BS+4*D**2<B
assert 1000*ax<tau/4 and 10000*bx<ax
u=Q('1e-5')
e=Q('1e-7')
occ=26*(1+u)/(1204*(1-u)*(1-e))+(2/BS+Q('.0003')+u)*(1+u)*(1+e)/((1-u)**2*(1-e)**2)
assert occ<Q(26,7)
print('occupancy upper',dec(occ))


# All decisions below use integers or rational numbers. Decimal prints are diagnostic.
assert occ<Q('3.714111119030626')<Q(26,7)
assert 4*D*D+Q('1e-8') < (BS+4*D*D)/2
assert Q(81,80)*Q(20,21)==Q(27,28)
assert (Q(81,80)+Q('2e-19'))*(Q(20,21)+Q('2e-19'))<Q('.97')
assert (1+Q('1.02'))/(1-Q('.97'))<70
assert 70*(100+20*1100)*Q('1e-20')<Q('2e-14')
assert (1/(BS-Q('1e-7'))+Q('2e-14'))/(1-Q('8e-10'))-1/BS<Q('2e-6')
assert (2/BS+Q('8e-6'))*(1+Q('1e-8'))**2*(1+Q('1e-6'))<2/BS+Q('.0003')
assert (1-alpha)*(1-2*r)==Q(375,512)
assert 1-alpha+2*r*(2*r+(1-2*r)*alpha)==1-Q(65,16384)
def ln1(x):
    assert 1<=x<=2
    z=F(x-1,x+1)
    lo=2*sum(z**(2*j+1)/(2*j+1) for j in range(50))
    return lo,lo+2*z**101/(101*(1-z*z))
l2,u2=ln1(2)
assert l2>Q('0.6931471803') and u2<Q('0.6931471808')
def third(A,N):
    m=A.bit_length()-1
    lo,hi=ln1(F(A,2**m))
    return N+m+lo/u2,N+m+hi/l2
a=3350005
assert 2**4<26<=2**5 and 4000*a*a+1<2**99
assert 3350000*l2>2322043
assert Q('.99')*D*2322043>Q('1204.50')
assert (Q(198,2322043))**2<Q('7.272e-9') and 4*Q('.99')/2322043<Q('.005')
for label,A,N,base in [
    ('Peng26',26**8,128000010,'128000047.603517'),
    ('145 comparator',145**10,4000000000012,'4000000000083.799090'),
    ('intermediate',26**8,26800010,'26800047.603517'),
    ('new',10**6*26**3*a**2,10050012,'10050089.384351')]:
    l,h=third(A,N)
    assert Q(base)<l<=h<Q(base)+Q('1e-6')
    print(label,'third binary log strictly between',base,'and',str(Decimal(base)+Decimal('1e-6')))
ee=sum(Q(1,factorial(i)) for i in range(601))
assert Q('6.997')/Q('19.0001')>1/ee+Q('1e-5')
assert Q('6.9991')<Q('6.9999')
b9=int(2*ee*116946569**127)
assert int(2*(ee+Q(2,factorial(601)))*116946569**127)==b9
print('Comparison endpoint B9 only, SHA256 bare decimal',sha256(str(b9).encode()).hexdigest())
print('B9 digits',len(str(b9)),'bits',b9.bit_length())
assert len(str(b9))==1026 and b9.bit_length()==3407
# Direct CRT projector tests. n1 and n2 need be units only in their own column.
def inv(a,m):return pow(a,-1,m)
tests=shared=cross=nonunit=neg=0
for G,q1,q2,r1,r2 in [(1,1,2,1,3),(5,2,3,7,11),(3,5,7,2,11)]:
    J=q1*q2
    d1,d2=G*q1*r1,q2*r2
    C=d1*d2
    for s in range(1,25):
        if gcd(s,G*J)>1: continue
        for n1,n2 in product(range(1,65),repeat=2):
            if n1==n2 or (n1-n2)%s or gcd(n1,n2)>1 or gcd(n1,d1)>1 or gcd(n2,G*d2)>1:continue
            t=(n1-n2)//s
            for A in [13,-17]:
                b1,b2,m0=1,3 if q2==2 else 2,1
                v=(Q(A,C*s*n1)+Q(A*t*inv(d1*n2,d2*n1),d2*n1)
                   +Q((b1-A)*inv(C//q1*s*n1,q1),q1)+Q((b2-A)*inv(C//q2*s*n2,q2),q2)
                   +Q((m0-A*inv(n1,G))*inv(C//G*s,G),G))
                m=v*C*s
                assert m.denominator==1
                assert (m-m0)%G==0 and (m*n1-b1)%q1==0 and (m*n2-b2)%q2==0
                assert (m*n1-A)%(s*r1)==0 and (m*n2-A)%(s*r2)==0
                tests+=1
                shared+=gcd(s,r1*r2)>1
                cross+=gcd(n1,d2)*gcd(n2,d1)>1
                nonunit+=gcd(t,G*J)>1
                neg+=t<0
assert min(shared,cross,nonunit,neg)>0
print('Small T2 tests, shared, cross-nonunits, nonunit t, negative t',tests,shared,cross,nonunit,neg)
for S in [8,32,128]:
    V=S*S
    def agree(s):
        j,p=divmod(V,s)
        return (s-p)*j*j+p*(j+1)**2
    raw=sum(agree(s) for s in range(S,2*S))
    weighted=sum(Q(agree(s),s) for s in range(S,2*S))
    assert 2*raw>=V**2 and weighted*S<=raw
    print('Unweighted pair sum / (V^2/S), weighted ratio', S, Q(raw*S,V**2), dec(weighted*S/V**2))
print('Rational checks passed. Small data tests are regression tests only.')

