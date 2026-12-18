"""Rebuild the private selection proof in an empty directory and replay from scratch.

Uses Python 3.10+, Lean 4.33.0 and precompiled Mathlib. No network requests.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCES = ROOT/'src'
TARGET = 'Adaptive'


def dependencies(target):
    graph = {}
    def visit(name):
        if name.startswith("Mathlib."):
            return
        if name in graph:
            return
        source = SOURCES/(name+'.lean')
        text = source.read_text()
        imports = re.findall(r'^import\s+(\S+)', text, re.MULTILINE)
        graph[name] = {i for i in imports if not i.startswith("Mathlib.")}
        for i in graph[name]:
            visit(i)
    visit(target)
    return graph


def audit():
    files = ROOT/'SHA256SUMS'
    if files.is_file():
        for line in files.read_text().splitlines():
            expected, name = line.split('  ', 1)
            if hashlib.sha256((ROOT/name).read_bytes()).hexdigest() != expected:
                raise SystemExit(f'File hash mismatch for {name}')
        print('File hashes agree.', flush=True)
    for path in SOURCES.glob('*.lean'):
        # This is a hygiene check. The main assurance comes from the kernel
        # replay and from the printed axiom dependencies of the final result.
        if re.search(r'\b(sorry|admit|sorryAx|native_decide)\b|^\s*axiom\s', path.read_text(), re.M):
            raise SystemExit(f'Unexpected trust construct in {path.name}')


def library_paths():
    if os.environ.get('MATHLIB_ROOT'):
        root = Path(os.environ['MATHLIB_ROOT']).expanduser().resolve()
        libs = [root/'.lake/build/lib/lean']
        libs += sorted(root.glob('.lake/packages/*/.lake/build/lib/lean'))
        if not libs[0].is_dir():
            raise SystemExit('Expected a compiled Mathlib tree under MATHLIB_ROOT.')
    elif os.environ.get('LEAN_PATH'):
        libs = [Path(p).expanduser().resolve() for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    else:
        raise SystemExit('Set MATHLIB_ROOT or LEAN_PATH. See README.md.')
    return libs


def run(build, env, command):
    p = subprocess.run(command, cwd=build,env=env,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if p.returncode:
        print(p.stdout, flush=True)
        raise RuntimeError('Verification failed in '+' '.join(command))
    if re.search(r'\bsorryAx\b',p.stdout):
        raise RuntimeError('Unexpected proof dependency.')
    for row in p.stdout.splitlines():
        if 'depends on axioms:' in row:
            names = set(row.split('[',1)[1].split(']',1)[0].split(', '))
            if not names <= {'propext','Classical.choice','Quot.sound'}:
                raise RuntimeError(row)
    return p.stdout


def build_all(work, jobs, target):
    graph = dependencies(target)
    if target == TARGET:
        extra = set(p.stem for p in SOURCES.glob('*.lean'))-graph.keys()
        if extra:
            raise SystemExit(f'Unexpected unused files {extra}')
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join(str(p) for p in [work,*library_paths()])
    version = run(work,env,['lean','--version'])
    if 'version 4.33.0,' not in version:
        raise SystemExit('Use the Lean 4.33.0 release listed in lean-toolchain.')
    print(version.strip(), flush=True)
    for mod in graph:
        shutil.copyfile(SOURCES/(mod+'.lean'),work/(mod+'.lean'))
    def compile_one(mod):
        return run(work,env,['lean','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean'])
    running,done = {},set()
    output = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph or running:
            for mod in sorted(list(graph)):
                if len(running) >= jobs:
                    break
                if graph[mod] <= done:
                    del graph[mod]
                    running[pool.submit(compile_one,mod)]=mod
            if not running:
                raise RuntimeError('Cyclic local dependency.')
            for future in wait(running, return_when=FIRST_COMPLETED)[0]:
                mod = running.pop(future)
                output[mod]=future.result()
                done.add(mod)
                print('Checked',mod,flush=True)
    for mod in sorted(output):
        for row in output[mod].splitlines():
            if 'depends on axioms' in row:
                print(row,flush=True)
    if target==TARGET and not all("'Selection.Horizons."+name+"' depends on axioms:" in ''.join(output.values()) for name in ('all_horizons','adaptive_horizons','objectives','attained','legal_denominator','policy_bound')):
        raise RuntimeError('Main axiom report is missing.')
    print('Replaying',target,'and dependencies in a fresh kernel environment.',flush=True)
    print(run(work,env,['leanchecker','--fresh','--verbose',target]).strip(),flush=True)
    print('Fresh kernel replay passed.',flush=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--target',default=TARGET,choices=sorted(p.stem for p in SOURCES.glob('*.lean')))
    args=ap.parse_args()
    if not 1<=args.jobs<=8:
        raise SystemExit('Use one to eight jobs.')
    audit()
    with tempfile.TemporaryDirectory(prefix='selection-proof-') as base:
        build_all(Path(base),args.jobs,args.target)


if __name__=='__main__':
    main()
