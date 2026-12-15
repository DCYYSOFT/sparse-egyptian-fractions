"""Offline rebuild and axiom audit. Python >=3.10, no Lake or additional packages."""
from pathlib import Path
import tempfile, subprocess, os, json, hashlib, re, sys

root=Path(__file__).resolve().parents[1]
src=root/"lean"
log=root/"logs"
log.mkdir(exist_ok=True)
work=root/"work"
work.mkdir(exist_ok=True)
lean=Path(os.getenv("LEAN","/tmp/e287tool/bin/lean")).resolve()
math=Path(os.getenv("MATHLIB","/tmp/e287math")).resolve()
names="Foundation Grouping Avoid Residues Edges Selection Translation Template Extrema Numerics Scale Endpoint Occupancy Moments Instances DecimalCut".split()
def require(b,msg):
    if not b: raise RuntimeError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def inventory():
    require({x.stem for x in src.glob("*.lean")} - {"Audit"}==set(names),"source inventory")
    out=[]
    types={}
    for n in names:
        text=(src/(n+'.lean')).read_text()
        require(not re.search(r'\b(sorry|admit|native_decide|axiom|opaque|unsafe|extern|implemented_by|run_tac|run_cmd|implementedBy|ofReduceBool|ofReduceNat|elab|macro|partial|sorryAx|exact\?|by_contra\?)\b|#eval',text),n)
        ns="E287.Extrema." if n=="Extrema" else "E287."
        for kind,k in re.findall(r'^(?:noncomputable )?(theorem|def|structure) ([^\s:(]+)',text,flags=re.M):
            out.append(ns+k)
            types[ns+k]=kind
            if kind=="structure":
                for t in ["mk"]+({"Params":"hk ha sz wide","Prefix":"box codes clean unique"}[k].split()):
                    out.append(ns+k+"."+t)
                    types[out[-1]]="constructor or projection"
    code='import DecimalCut\nimport Moments\n\n'+'\n'.join('#print axioms '+i for i in out)+'\n'
    f=src/'Audit.lean'
    if '--generate-audit' in sys.argv:
        f.write_text(code)
        print(len(out),'entries generated')
        sys.exit(0)
    require(f.read_text()==code,'Audit.lean out of date')
    return out,types

def source_tree():
    pinned=json.loads((src/'pins.json').read_text())['packages']
    rev=pinned[0]['rev']
    require((math/'lean-toolchain').read_text().strip()==(src/'lean-toolchain').read_text().strip(),'toolchain')
    deps=json.loads((math/'lake-manifest.json').read_text())['packages']
    require({p['name']:p['rev'] for p in pinned[1:]}=={p['name']:p['rev'] for p in deps},'dependency pins')
    h=hashlib.sha256()
    # Deterministic digest over relative path and digest of every Mathlib source.
    fs=sorted((math/'Mathlib').rglob('*.lean'))+[math/'Mathlib.lean']
    for f in fs:
        h.update((sha(f.read_bytes())+'  '+str(f.relative_to(math))+'\n').encode())
    msg='Mathlib '+rev+'\nSources '+str(len(fs))+' SHA256 '+h.hexdigest()+'\n'
    require((src/'source-tree.txt').read_text()==msg,"Mathlib source tree differs from checked snapshot\n"+msg)
    return msg,[math/'.lake/packages'/p['name']/'.lake/build/lib/lean' for p in pinned[1:]]

def run():
    out,types=inventory()
    msg,paths=source_tree()
    ver=subprocess.check_output([lean,'--version'],text=True)
    require("version 4.36.0," in ver and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in ver,ver)
    with tempfile.TemporaryDirectory(dir=work) as t, (log/'build.log').open('w') as fh:
        def emit(x):
            print(x,flush=True)
            print(x,file=fh,flush=True)
        emit(ver.strip())
        emit(msg.strip())
        emit('Clean build in an empty temporary directory. No Lake invocation.')
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p) for p in
            [t,*paths,math/'.lake/build/lib/lean',lean.parent.parent/'lib/lean']))
        for n in [*names,'Audit']:
            args=[lean,'-j','2','-s','131072','-o',Path(t)/(n+'.olean'),n+'.lean']
            result=subprocess.run(args,cwd=src,capture_output=True,text=True,env=env)
            x=result.stdout+result.stderr
            if result.returncode or 'warning:' in x or 'error:' in x or (n!='Audit' and x):
                emit(x)
                raise RuntimeError(n)
            emit('OK  '+n+'.lean  '+sha((src/(n+'.lean')).read_bytes()))
        (log/'axioms.log').write_text(x)
        allowed={'propext','Classical.choice','Quot.sound'}
        got={}
        for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",x):
            got[m[1]]=set(x.strip() for x in m[2].split(',')) if m[2] else set()
        require(set(got)==set(out),str(set(got)^set(out)))
        used=set().union(*got.values())
        require(used <= allowed,str(used))
        emit('Axiom lists checked for '+str(len(out))+' declarations including '+
             str(sum(t=='theorem' for t in types.values()))+' theorems. Union = '+', '.join(sorted(used)))
        emit('No diagnostic warnings or forbidden source tokens. All modules rebuilt.')
if __name__=='__main__':run()
