#!/usr/bin/env python3
"""Clean, serial, source-only replay of the bounded Erdős 287 theorem."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
PREFIX = """
Basic Sequence Finite Rational Coverage SmallLayers Endpoint Harmonic Layers Five
Row PrimeCheck Primes FinBridge FiniteR9 Audit
ExtensionRow ExtensionEndpoint Extension ExtensionAudit
R77Batch R77Data R77Primes R77Interval R77 R77Audit
R78Fast R78Small R78Core R78Interval R78Precision
""".split()
AUDIT = """
R9.finite_R9 R72.finite_R72 R72.finite_extra_row R77.finite_R77 R78.B2209.finite
R78.increment R78.endpoint_decimal R78.digits R78.strict_extension
R78.finite_R78 R78.frozen_statement R78.linked_statement
""".split()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def sources():
    entries = set()
    for line in (ROOT / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        h, name = line.split('  ', 1)
        p = ROOT / name
        require(p.is_file() and not p.is_symlink() and p.resolve() == p and
                ROOT in p.parents and p not in entries, 'Invalid entry ' + name)
        require(digest(p) == h, 'Hash mismatch in ' + name)
        entries.add(p)
    expected = set((ROOT / 'Erdos287').glob('*.lean')) | set((ROOT / 'certificates').glob('*'))
    expected.update(ROOT / name for name in ['check.py', 'statement.txt', 'endpoint.txt',
                    'lean-toolchain', 'lake-manifest.json', 'lakefile.toml', 'audit.lean'])
    require(expected <= entries, 'Missing source in SHA256SUMS')
    lock = json.loads((ROOT / 'lake-manifest.json').read_text(encoding='utf-8'))
    require([x['rev'] for x in lock['packages'] if x['name'] == 'mathlib'] == [MATHLIB],
            'Wrong Mathlib revision')
    require((ROOT / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.36.0',
            'Wrong toolchain pin')
    print('Verified', len(entries), 'files. SHA256SUMS', digest(ROOT / 'SHA256SUMS'), flush=True)
    return entries


def modules():
    names = PREFIX.copy()
    starts = sorted(int(p.stem[len('R78Block'):]) for p in (ROOT / 'Erdos287').glob('R78Block*.lean'))
    require(len(starts) == 33 and starts[0] == 177 and starts[-1] == 2209, 'Block inventory mismatch')
    i = 177
    for first in starts:
        names.extend(['R78Block' + str(first), 'R78Link' + str(first)])
        text = (ROOT / 'Erdos287' / ('R78Block%d.lean' % first)).read_text(encoding='utf-8')
        pairs = text.split('def pairs : List Row := [')[1].split(']')[0]
        require(first == i, 'Nonconsecutive row numbers')
        i += len(re.findall(r'\(\d+,127\)', pairs))
    require(i == 2249, 'Expected rows 177 to 2248')
    names.append('R78')
    require(len(names) == 98 and set(names) == {p.stem for p in (ROOT / 'Erdos287').glob('*.lean')},
            'Unexpected Lean modules')
    seen = set()
    for name in names + ['audit']:
        p = ROOT / ('audit.lean' if name == 'audit' else 'Erdos287/' + name + '.lean')
        text = p.read_text(encoding='utf-8')
        for dep in re.findall(r'^import Erdos287\.(\w+)', text, re.M):
            require(dep in seen, 'Missing or misordered import ' + dep)
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx)\b', text),
                'Unexpected proof directive in ' + name)
        seen.add(name)
    original = (ROOT / 'statement.txt').read_text(encoding='utf-8').strip()
    bound = 's ⟨k-1, by omega⟩ ≤ ⌊2 * (5481495030379787 : ℝ)^127 * Real.exp 1⌋₊ →'
    bounded = original.replace('3 ≤ max_gap k s', bound + '\n    3 ≤ max_gap k s')
    literal = '  ' + bounded.replace('\n', '\n  ')
    source = (ROOT / 'Erdos287/R78.lean').read_text(encoding='utf-8')
    require(bound in bounded and source.count(literal) == 2 and
            literal in (ROOT / 'audit.lean').read_text(encoding='utf-8'), 'Statement mismatch')
    decimal = (ROOT / 'endpoint.txt').read_text(encoding='utf-8').strip()
    require(len(decimal) == 2000 and decimal.isdecimal() and decimal in source,
            'Decimal endpoint file mismatch')
    return names


def dependencies():
    supplied = os.environ.get('ERDOS287_MATHLIB_PATH')
    if supplied:
        print('Using caller-supplied dependency cache. Its provenance must be checked separately.')
        value = supplied
    else:
        value = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'],
                                        cwd=ROOT, text=True).strip()
        rev = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True,
                                      cwd=ROOT / '.lake/packages/mathlib').strip()
        require(rev == MATHLIB, 'Wrong Mathlib checkout')
    dirs = []
    for s in value.split(os.pathsep):
        require(s, 'Empty search path component')
        p = (ROOT / s).resolve()
        if p == (ROOT / '.lake/build/lib/lean').resolve():
            continue
        require(p != ROOT and not (p / 'Erdos287').exists() and not (p / 'Erdos287.olean').exists(),
                'Dependency path contains project objects')
        dirs.append(p)
    require(any((d / 'Mathlib/NumberTheory/Harmonic/EulerMascheroni.olean').is_file()
                for d in dirs), 'Mathlib objects unavailable. See README.md')
    return dirs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--files-only', action='store_true', help='check source inventory only')
    group.add_argument('--out', type=Path, help='new directory for clean objects and logs')
    args = parser.parse_args()
    seal = digest(ROOT / 'SHA256SUMS')
    entries = sources()
    names = modules()
    if args.files_only:
        print('Source inventory and literal statement matched. No Lean invocation.')
        return
    version = subprocess.check_output(['lean', '--version'], cwd=ROOT, text=True).strip()
    require('version 4.36.0,' in version and LEAN in version, 'Unexpected Lean version ' + version)
    print(version, flush=True)
    deps = dependencies()
    out = args.out.resolve()
    require(not out.exists() and ROOT not in out.parents, 'Choose a new output directory outside the source tree')
    out.mkdir(parents=True)
    lib = out / 'lib'
    logs = out / 'logs'
    (lib / 'Erdos287').mkdir(parents=True)
    logs.mkdir()
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(map(str, [lib] + deps))
    # Keep project files resident on systems with on-demand file storage.
    held = [p.open('rb') for p in entries]
    start = time.monotonic()
    results = []
    for i, name in enumerate(names + ['audit'], 1):
        final = name == 'audit'
        file = 'audit.lean' if final else 'Erdos287/' + name + '.lean'
        cmd = ['lean', '-j1', '-s', '131072']
        obj = lib / 'Erdos287' / (name + '.olean')
        if not final:
            require(not obj.exists(), 'Unexpected existing object ' + name)
            cmd.extend(['-o', str(obj)])
        log = logs / ('R9Audit.log' if name == 'Audit' else name + '.log')
        now = time.monotonic()
        print(f'[{i:02d}/99] {file}', flush=True)
        with log.open('xb') as f:
            proc = subprocess.run(cmd + [file], cwd=ROOT, env=env, stdout=f, stderr=subprocess.STDOUT)
        msg = log.read_text(encoding='utf-8')
        if proc.returncode or any(x in msg for x in ['error:', 'warning:', 'sorryAx']):
            raise SystemExit('Lean failed. See ' + str(log) + '\n' + msg[-2000:])
        record = dict(source=file, seconds=round(time.monotonic()-now, 3),
                      source_sha256=digest(ROOT / file), log_sha256=digest(log))
        if not final:
            held.append(obj.open('rb'))
            record['object_sha256'] = digest(obj)
        else:
            for thm in ['Erdos287.' + n for n in AUDIT] + ['check_statement']:
                line = "'" + thm + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
                require(line in msg.splitlines(), 'Missing axiom audit for ' + thm)
                print(line)
        results.append(record)
    require(len(list(lib.rglob('*.olean'))) == len(names), 'Object count mismatch')
    require(digest(ROOT / 'SHA256SUMS') == seal and entries == sources(), 'Changed source tree')
    report = dict(lean_commit=LEAN, mathlib_pin=MATHLIB, seal=seal, modules=len(names),
                  elapsed_seconds=round(time.monotonic()-start, 3), fresh_import=True, records=results)
    (out / 'result.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    for f in held:
        f.close()
    print('PASS. Clean build of 98 modules and fresh-process literal statement and axiom audit.')


if __name__ == '__main__':
    main()
