"""Build all project modules into a fresh directory, then import in a separate process."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import argparse,os,re,subprocess,tempfile
parser=argparse.ArgumentParser()
parser.add_argument('--jobs',type=int,default=4)
args=parser.parse_args()
root=Path.cwd()
out=Path(tempfile.mkdtemp(prefix='check.',dir=root))
(out/'LargeGaps').mkdir()
src={p.stem:p for p in sorted(Path('LargeGaps').glob('*.lean'))}
deps={k:set(re.findall(r'^import LargeGaps\.(\w+)',v.read_text(),re.M)) for k,v in src.items()}
assert all(d <= src.keys() for d in deps.values())
env=os.environ.copy()
libs=[x for x in env['LEAN_PATH'].split(os.pathsep) if x and Path(x).resolve()!=(root/'.lake/build/lib/lean').resolve()]
assert all(not (Path(x)/'LargeGaps').exists() for x in libs)
env['LEAN_PATH']=os.pathsep.join([str(out)]+libs)
def run(k):
    cmd=['lean','-j2','-o',str(out/'LargeGaps'/(k+'.olean')),str(src[k])]
    proc=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
    (out/(k+'.log')).write_bytes(proc.stdout)
    if proc.returncode:
        print(proc.stdout.decode(),flush=True)
        raise RuntimeError(k)
print('Fresh output directory',out.name,flush=True)
subprocess.run(['lean','--version'],check=True,env=env)
done=set()
running={}
pending=set(src)
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while pending or running:
        for k in sorted(pending):
            if len(running)>=args.jobs:break
            if deps[k]<=done:
                pending.remove(k)
                running[pool.submit(run,k)]=k
        assert running
        for f in wait(running,return_when=FIRST_COMPLETED).done:
            f.result()
            k=running.pop(f)
            done.add(k)
            print('Built',len(done),k,flush=True)
assert done==src.keys()
print('Independent import',flush=True)
subprocess.run(['lean','audit.lean'],env=env,check=True)
print('Unconditional audit passed')
