#!/usr/bin/env python3
"""Reproduce the exact checks in a disposable copy. Never refreshes the hashed originals."""
import argparse,hashlib,os,re,shutil,subprocess,sys,tempfile
from pathlib import Path

root=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--lean',action='store_true',help='compile all delivered Lean sources from scratch')
p.add_argument('--pdf',action='store_true',help='render and inspect the delivered PDF')
p.add_argument('--tex',action='store_true',help='rebuild and inspect a copy of the paper with Tectonic')
opts=p.parse_args()
def check(ok,why):
    if not ok:raise RuntimeError(why)
def validate():
    files={}
    for line in (root/'SHA256SUMS').read_text().splitlines():
        ref,name=line.split('  ',1)
        path=Path(name)
        check(not path.is_absolute() and '..' not in path.parts and name not in files,'invalid entry')
        check(hashlib.sha256((root/path).read_bytes()).hexdigest()==ref,name+' hash mismatch')
        files[name]=ref
    print('Verified',len(files),'SHA256 entries',flush=True)
    return files
def execute(args,cwd):
    r=subprocess.run(args,cwd=cwd,capture_output=True,text=True)
    if r.returncode:
        print(r.stdout,r.stderr,file=sys.stderr)
        raise RuntimeError('command failed '+str(args))
    return r.stdout
def run(f,*args):
    return execute([sys.executable,'-B',f,*args],copy)

manifest=validate()
(root/'work').mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=root/'work') as temp:
    copy=Path(temp)
    for name in manifest:
        if name.split('/')[0] in ('certificates','lean','manuscript'):
            (copy/name).parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(root/name,copy/name)
    (copy/'logs').mkdir(exist_ok=True)
    print(run('certificates/generate.py').strip(),flush=True)
    run('certificates/build.py','--generate-audit')
    for name in ('lean/Extrema.lean','lean/Audit.lean','certificates/extrema.csv'):
        check((copy/name).read_bytes()==(root/name).read_bytes(),name+' regeneration mismatch')
    arithmetic=run('certificates/check.py')
    check(arithmetic==(root/'logs/arithmetic.log').read_text(),'arithmetic replay differs')
    print('Regeneration, rational replay and stored arithmetic log agree.',flush=True)
    if opts.lean:
        print(run('certificates/build.py').strip(),flush=True)
        check((copy/'logs/axioms.log').read_text()==(root/'logs/axioms.log').read_text(),'axiom reports differ')
        print('Fresh kernel build and full axiom audit agree.',flush=True)
    if opts.pdf:
        print(run('certificates/pdfcheck.py').strip(),flush=True)
    if opts.tex:
        target=copy/'manuscript'
        (target/'paper.pdf').unlink()
        (target/'paper.log').unlink()
        execute([os.getenv("TECTONIC","tectonic"),'--keep-logs','paper.tex'],target)
        print('Rebuilt PDF in disposable copy.',flush=True)
        print(run('certificates/pdfcheck.py').strip(),flush=True)
print('All requested checks passed.',flush=True)
