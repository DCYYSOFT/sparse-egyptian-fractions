"""Generate exact extrema, witnesses and standalone Lean proofs. Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import ast, re, csv
ROOT=Path(__file__).resolve().parents[1]
NAMES=['q','x','z','r']
def number(v):
    v=F(v)
    return f'({v.numerator}/{v.denominator})' if v.denominator!=1 else str(v.numerator)
def rat_eval(expression,variables):
    def read(e):
        if isinstance(e,ast.Constant):return F(e.value)
        if isinstance(e,ast.Name):return variables[e.id]
        if isinstance(e,ast.UnaryOp):return -read(e.operand)
        a,b=read(e.left),read(e.right)
        if isinstance(e.op,ast.Add):return a+b
        if isinstance(e.op,ast.Sub):return a-b
        if isinstance(e.op,ast.Mult):return a*b
        if isinstance(e.op,ast.Div):return a/b
        raise ValueError(e)
    return read(ast.parse(expression,mode="eval").body)
def sub(s,table):
    return re.sub(r'[A-Za-z_]+',lambda m:"("+table[m[0]]+")" if m[0] in table else m[0],s)
def domain(row,ty):
    d,b,t,base,slope={'Original':('1/3200','27/50','1/20000000000','2917/10000','11/50'),
      'Modified':('131/250000','5417/10000','1/20000000000','2891/10000','1/3'),
      'Classical':('1/1000000','5384/10000','1/10000000','2917/10000','416/1000')}[row]
    l='1/2-q-'+t
    g=base+'+('+slope+')*(x-('+l+'))'
    a={'t':t,'b':b,'g':g,'s':'x-r','n':'1-z' if ty=='I' else 'z','m':'z' if ty=='I' else '1-z'}
    cap='('+g+')-3*q-('+t+')' if ty=='I' else 'z-('+t+')'
    return [('0','2*('+d+')'),(l,b), (g,'q+x') if ty=='I' else ('1-3*('+g+')','1/4'),
        ('x-('+cap+')',b+'-('+cap+')')], a
def vertex(bounds,bits):
    vv={}
    for i,sides in enumerate(bounds):
        vv[NAMES[i]]=rat_eval(sides[bits[i]],vv)
    return vv
def derive(row,ty,eqns):
    dom,ab=domain(row,ty)
    result=[]
    for name,forms in eqns:
        formulas=[sub(e,ab) for e in forms.split('|')]
        data=[(max(rat_eval(s,v) for s in formulas),b,v)
            for b in product(range(2),repeat=4) for v in [vertex(dom,b)]]
        top,corner,w=max(data,key=lambda a:a[0])
        result.append((name,ty,dom,formulas,top,corner,w))
    return result
def round69(row):
    if row=='Classical':
        return derive(row,'I',[
          ('I diag','(3*q+s-m)/2'),('I term1','4*q+4*r+2*s-2'),
          ('I term2','5*q+4*r+s-1-m'),('I term3','4*q+3*r+2*s-1-m'),('I term4','5*q+2*r+s-3*m')])+derive(row,'II',[
          ('II natural1','3*q+r-s/2+n-1/2'),('II natural2','5*q/2+r/2+5*n/4-1/2'),
          ('II natural3','17*q/8+3*r/4+n-1/2'),('II enlarged1','6*q+2*(n-s)-n'),
          ('II enlarged2','5*q+(n-s)+n/2-r'),('II enlarged3','17*q/4+(n-s)-r/2')])
    return derive(row,'I',[
      ('grouping upper','g-1/3'),('grouping smooth','1/4-g'),('grouping merge','2/7-g'),
      ('total main','q+x-55/100'),('I diag','(3*q+s-m)/2'),('I zero','(5*q+2*r+s-3*m)/4'),
      ('I regular4','5*q+4*r+s-1-m'),('I exceptional4','5*q+4*r+s-1-m+7/32*(2*x-31/16*(q+2*r))'),
      ('I switched length','2*r+s+m-1-375/512*(q+2*r)'),('I Q<R','q-r'),
      ('I Q2R2S','2*q+2*r+s-1'),('I Q2S','2*q+s-m'),('I Qx','q+1-x-2*m'),
      ('I C','24/100-s+q/2'),('I length small','29/100-375/512*(q+2*r)')])+derive(row,'II',[
      ('II natural diag','3*q+r-s/2+n-1/2'),('II natural spectral','5*q/2+r/2+5*n/4-1/2+7/64*(r-q/2)'),
      ('II enlarged diag2','6*q+2*(n-s)-n'),('II enlarged spectral2','5*q+(n-s)+n/2-r+7/32*(r-q/2)'),
      ('II Q4/S','4*q-s'),('II Q4R2V','4*q+2*r+n-1'),('II C','1/5-r+q/2'),
      ('II S','1/26-s'),('II V','1/15-n'),('II M','n-26/100'),('II R1','r+3*(q+n)/2-1+t'),
      ('II R2','r+s-1+t'),('II mixed','s+q+r-56/100')])
def round71():
    out=[]
    for branch in ['I','N','E']:
        if branch=='I':
            ty='I'
            pairs=[('K','n-s'),('H','q+r+s-m'),('U','q'),('V','2*r'),('T','r+H'),('C','s'),('D','n'),
                   ('pref','1+q+m-2*r-s'),('norm','r+H-q/2'),('det','q+s+n+r+H'),('target','1')]
        else:
            ty='II'
            pairs=[('K','n-s'),('H','2*q+2*r+s-m' if branch=='N' else '2*q'),
                   ('U','q+2*n'),('V','q'),('T','K+n+H'),('C','r+n'),('D','r'),
                   ('pref','2*q+K+m+1-2*r-2*s'),('norm','n+H-q'),('det','K+2*q+2*r+2*n+H'),('target','m+2*n-s')]
        pairs += [('L','U+V'),('P','V+C-D'),('diag','(pref+det)/2-target'),
                  ('zero','(pref+norm+D+(U+T)/2)/2-target'),
                  ('reg','(pref+norm+D+U+(V+P)/2)/2-target'),('gain','2*C+V-31/16*L' if ty=='I' else '2*C-U')]
        ab={}
        for n,e in pairs:ab[n]=sub(e,ab)
        tests=[]
        if branch=='N':tests += [('II H maximum over S with cutoff','2*q+H-s+4/1000000000000000000|4*q-s+4/1000000000000000000'),
          ('II small phase','2*(q+r+s)-2*m-n'),('II Q4/S','4*q-s')]
        tests+=[(branch+' trace length','0-L|P-L'),(branch+' trace small argument','24/100+U/2-C'),
          (branch+' frequency length','T-L')]
        if branch=='I':tests += [('I switch','0-375/512*L|P-375/512*L'),('I H*Q/R','H+q-r+5/1000000000000000000')]
        tests+=[(branch+' '+k,e) for k,e in [('diagonal','diag'),('zero','zero'),('regular','reg'),('exceptional','reg+7/128*gain')]]
        if branch=='N':tests += [('II extra sqrtQ','diag+q/2')]
        out+=derive('Modified',ty,[(n,sub(e,ab)) for n,e in tests])
    return out

def write():
    lines=['import Foundation','','namespace E287.Extrema','','set_option maxHeartbeats 1200000','']
    rows=[]
    for row,key in [('Original','A'),('Modified','B'),('Classical','C'),('Modified','D')]:
        cases=round69(row) if key!='D' else round71()
        if key!='D':
            for ty in ['I','II']:
                cond=[]
                for var,(lo,hi) in zip(NAMES,domain(row,ty)[0]):
                    cond.extend([lo+' ≤ '+var,var+' ≤ '+hi])
                lines+=['def '+row+ty+' (q x z r : ℝ) : Prop :=','  '+' ∧\n  '.join(cond),'']
        for i,(label,ty,dom,forms,top,corn,w) in enumerate(cases,1):
            name=f'{key}{i:02d}'
            expr=forms[0] if len(forms)==1 else 'max ('+forms[0]+') ('+forms[1]+')'
            test=row+ty
            claim='('+number(top)+' : ℝ)'
            witness=', '.join(map(number,w.values()))
            proof='linarith' if len(forms)==1 else 'apply max_le <;> linarith'
            fin='0 < '+claim if top>0 else (claim+' + 1/1000000000000000 < -(1/80000000000)' if key=='D' and label.split()[-1] in ('diagonal','zero','regular','exceptional') else claim+' < 0')
            assert (top>0)==(label=='II extra sqrtQ')
            lines += [f'/-- {label}. Continuous upper bound, exact attainment, and sign. -/',
                'theorem '+name+' :',
                '    (∀ q x z r : ℝ, '+test+' q x z r → '+expr+' ≤ '+claim+') ∧',
                '    (∃ q x z r : ℝ, '+test+' q x z r ∧ '+expr+' = '+claim+') ∧',
                '    '+fin+' := by',
                '  refine ⟨?_, ?_, by norm_num⟩',
                '  · intro q x z r H','    unfold '+test+' at H',
                '    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩','    '+proof,
                '  · refine ⟨'+witness+', ?_⟩','    norm_num ['+test+(', max_def' if len(forms)>1 else '')+']','']
            rows.append([name,label,test,expr,str(top),''.join(map(str,corn)),*map(str,w.values())])
    assert len(rows)==94
    lines+=['end E287.Extrema','']
    (ROOT/'lean/Extrema.lean').write_text('\n'.join(lines))
    with (ROOT/'certificates/extrema.csv').open('w',newline='') as f:
        z=csv.writer(f)
        z.writerow(['id','label','domain','expression','maximum','corner',*NAMES])
        z.writerows(rows)
    print('Generated 28 + 28 + 11 extrema and 27 completed-rectangle comparisons.')
if __name__=='__main__':write()

