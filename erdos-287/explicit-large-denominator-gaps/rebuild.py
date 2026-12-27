"""Kernel compilation in an empty project output directory, followed by independent imports."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os, re, argparse, subprocess, tempfile, hashlib

parser = argparse.ArgumentParser()
parser.add_argument('--jobs', type=int, default=4)
parser.add_argument('--base', type=Path, default=Path('../large-denominator-gaps'))
args = parser.parse_args()
root = Path.cwd()
base = args.base.resolve()
src = {}
deps = {}
def add(key):
    if key in src:
        return
    path = (base if key.startswith('LargeGaps.') else root) / (key.replace('.', '/') + '.lean')
    code = path.read_text()
    src[key] = path
    deps[key] = set(re.findall(r'^import ((?:LargeGaps|Explicit)\.\w+)', code, re.M))
    for dep in sorted(deps[key]):
        add(dep)
for path in sorted(Path('Explicit').glob('*.lean')):
    add('Explicit.' + path.stem)
out = Path(tempfile.mkdtemp(prefix='check.', dir=root))
assert not list(out.iterdir())
for name in ['LargeGaps','Explicit']:
    (out/name).mkdir()
env = os.environ.copy()
libs = [str(Path(x).resolve()) for x in env['LEAN_PATH'].split(os.pathsep)
        if x and Path(x).resolve() != (root/'.lake/build/lib/lean').resolve()]
assert not any((Path(x)/name).exists() for x in libs for name in ['LargeGaps','Explicit'])
env['LEAN_PATH'] = os.pathsep.join([str(out)] + libs)
print('Fresh output directory',out.name,flush=True)
print('Modules',len(src),flush=True)
subprocess.run(['lean','--version'],env=env,check=True)
def digest(key):
    return hashlib.sha256(src[key].read_bytes()).hexdigest()
initial = {key:digest(key) for key in sorted(src)}
(out/'sources.sha256').write_text(''.join(f'{v}  {k.replace(".", "/")}.lean\n' for k,v in initial.items()))
def run(key):
    path = src[key]
    cmd = ['lean','-j2','-o',str(out/(key.replace('.','/')+'.olean')),str(path.relative_to(path.parent.parent))]
    p = subprocess.run(cmd, cwd=path.parent.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,env=env)
    (out/(key+'.log')).write_bytes(p.stdout)
    if p.returncode:
        print(p.stdout.decode()[:2000],flush=True)
        raise RuntimeError(key)
done = set()
running = {}
pending = set(src)
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while pending or running:
        for key in sorted(pending):
            if len(running)>=args.jobs:
                break
            if deps[key]<=done:
                pending.remove(key)
                running[pool.submit(run,key)] = key
        assert running
        for f in wait(running,return_when=FIRST_COMPLETED).done:
            f.result()
            key = running.pop(f)
            done.add(key)
            print('Built',len(done),key,flush=True)
assert done == src.keys()
assert initial == {key:digest(key) for key in src}
for path in ['Verify.lean','audit.lean']:
    print('Independent import',path,flush=True)
    p = subprocess.run(['lean',path],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/(path+'.log')).write_bytes(p.stdout)
    text = p.stdout.decode()
    print(text,flush=True)
    p.check_returncode()
    reports = [line for line in text.splitlines() if 'depends on axioms:' in line or 'does not depend on any axioms' in line]
    assert len(reports)==Path(path).read_text().count('#print axioms')
    for line in reports:
        if 'depends on axioms:' in line:
            assert set(line.split('axioms: [')[1].rstrip(']').split(', ')) <= {'propext','Classical.choice','Quot.sound'}
print('Unconditional audit passed',flush=True)
