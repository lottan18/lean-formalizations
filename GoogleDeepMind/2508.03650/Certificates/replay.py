"""Regenerate and kernel-check the Table 1 proof. The digest checks repeatability.
All mathematical inferences are checked in Lean, including the search trees.
"""
import concurrent.futures as futures
import csv, hashlib, os, shlex, subprocess, sys, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
JOBS = max(1, int(os.environ.get('JOBS','3')))

def fingerprint(folder):
    h = hashlib.sha256()
    files = sorted(folder.glob('*.lean'))
    for f in files:
        h.update(f.name.encode() + b'\0' + hashlib.sha256(f.read_bytes()).digest())
    return len(files), h.hexdigest()

def process(row, out, exe, build):
    n, k, mode = row['N'], row['bound'], row['generator']
    balanced = mode == 'balanced'
    path = out / (('bal' if balanced else 'ray')+n)
    def invoke(name, *args):
        subprocess.run([sys.executable,HERE/name,*args], cwd=out,check=True)
    invoke('balance.py' if balanced else 'span.py', n, row['cap'],row['depth'])
    if mode in ('reflect','batch'):
        invoke('ref.py',n)
    with (path/'seeds').open() as seed:
        subprocess.run([exe,n,row['penalty'],row['budget'],'2000000000',path/'cert'],
                       stdin=seed,cwd=out,check=True)
    emitter = {'base':'mk.py','split':'mkspan.py','reflect':'mkref.py',
               'batch':'stream.py','balanced':'stream.py'}[mode]
    invoke(emitter,path/'cert',n,k)
    mod = out / ('Lott'+n)
    if fingerprint(mod) != (int(row['files']),row['sha256']):
        raise ValueError('Generated Lean modules differ at '+n)
    print('Verified source digest for',n,flush=True)
    if build:
        with futures.ThreadPoolExecutor(max_workers=JOBS) as pool:
            list(pool.map(build, sorted(mod.glob('Part*.lean'))))
        build(mod/'All.lean')
        build(ROOT/'LottUpper188.lean' if n=='188' else mod/'Reduce.lean')

def main():
    if sys.byteorder != 'little':
        sys.exit('Use a little-endian machine for the binary search trace.')
    base = ROOT/'.lake'/'table'
    base.mkdir(parents=True, exist_ok=True)
    with (HERE/'Manifest.csv').open() as f:
        rows = list(csv.DictReader(f))
    with tempfile.TemporaryDirectory(prefix='check-',dir=base) as td:
        out = Path(td)
        exe = out/'search'
        subprocess.run(shlex.split(os.environ.get('CXX','c++'))+
                       ['-O3','-std=c++17',HERE/'fc.cpp','-o',exe],check=True)
        env = dict(os.environ)
        paths = env.get('LEAN_PATH','').split(os.pathsep)
        env['LEAN_PATH'] = os.pathsep.join([str(out)] + [str((ROOT/p).resolve()) for p in paths if p])
        env['LEAN_NUM_THREADS'] = '1'
        def build(file):
            cwd = ROOT if file.parent==ROOT else out
            rel = file.relative_to(cwd)
            obj = out/rel.with_suffix('.olean')
            obj.parent.mkdir(parents=True,exist_ok=True)
            print('Checking',rel,flush=True)
            run = subprocess.run(['lean','-j1','-o',obj,rel],cwd=cwd,env=env,
                              text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if run.stdout:
                print(run.stdout.rstrip(),flush=True)
            run.check_returncode()
            if 'sorryAx' in run.stdout or 'uses '+chr(96)+'sorry' in run.stdout:
                raise ValueError('Unexpected proof dependency in '+str(rel))
            return run.stdout
        if len(sys.argv)>1:
            if sys.argv[1]!='--source-only':
                sys.exit('usage: replay.py [--source-only [N ...]]')
            requested=set(sys.argv[2:]) or {row['N'] for row in rows}
            for row in rows:
                if row['N'] in requested:
                    process(row,out,exe,None)
                    requested.remove(row['N'])
            if requested:
                raise ValueError('Unknown endpoints '+str(sorted(requested)))
            print('Source comparison only. No Lean check was run.')
            return
        modules = ['LottUpper','LottContinuation','LottUpper143','LottUpper150',
                   'LottUpper156','LottUpper163','LottPackedCore','LottPackedSound',
                   'LottMirror','LottSimdCore','LottSimdRead','LottSimdCount','LottSimdSound']
        for name in modules:
            build(ROOT/(name+'.lean'))
        for row in rows:
            process(row,out,exe,build)
        logs = build(ROOT/'LottTable.lean') + '\n' + build(ROOT/'LottBounds.lean')
        axioms=[x for x in logs.splitlines() if 'depends on axioms:' in x]
        if axioms!=(ROOT/'TableAudit.txt').read_text().splitlines()[1:]:
            raise ValueError('Axiom report differs from TableAudit.txt')
        with (ROOT/'Table1.csv').open() as f:
            table = list(csv.DictReader(f))
        triples=[f"{x['N']},{x['Lean lower bound']},{x['Lean upper bound']}" for x in table]
        if len(triples)!=300 or triples!=[l for l in logs.splitlines() if l[:1].isdigit()]:
            raise ValueError('Printed bounds differ from Table1.csv')
        print('All 300 exported rows agree with the Lean check.')

if __name__ == '__main__':
    main()

