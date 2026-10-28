#!/usr/bin/env python3
"""Replay the frozen independent larger-of-two client with a built Vive checkout."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo', type=Path, required=True)
parser.add_argument('--output', type=Path, required=True)
parser.add_argument('--lake', default='lake')
parser.add_argument('--gcc', default='gcc')
parser.add_argument('--clang', default='clang')
parser.add_argument('--sanitizer-resource-dir', type=Path)
args = parser.parse_args()
fixture = Path(__file__).resolve().parent / 'fixture'
repo = args.repo.resolve()
core = repo / 'core'
out = args.output.resolve(); out.mkdir(parents=True)
lake = Path(shutil.which(args.lake)).absolute()
env = {**os.environ, 'PATH': f'{lake.parent}:' + os.environ['PATH'], 'LEAN_NUM_THREADS': '1',
       'VIVE_STDLIB': str(core / 'std'), 'PYTHONDONTWRITEBYTECODE': '1'}
cases = json.loads((fixture / 'cases.json').read_text())
operands = [','.join(map(str, c['input'])) + '/' + str(c['deny_allocation']) for c in cases]
tape = ''.join(' '.join(map(str, [*c['input'], c['deny_allocation']])) + '\n' for c in cases).encode()
counts = {}
commands = []

def invoke(site, name, argv, data=None):
    argv = [str(arg) for arg in argv]
    with subprocess.Popen(argv, cwd=core, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
        stdout, stderr = child.communicate(data)
    (site / name).write_bytes(stdout); (site / (name + '.stderr')).write_bytes(stderr)
    commands.append({'mode': site.name, 'step': name, 'pid': child.pid, 'exit': child.returncode, 'argv': argv})
    (out / 'commands.json').write_text(json.dumps(commands, indent=2) + '\n')
    if child.returncode:
        raise SystemExit(f'{site.name}/{name}: {stderr.decode()}')
    return stdout

def load_rows(data):
    rows = list(map(json.loads, data.splitlines()))
    assert len(rows) == len(cases) == 192
    for row, case in zip(rows, cases):
        assert (row['status'], row['words']) == (case['status'], case['words']), (case, row)
    return rows

for mode in ('inline', 'shared'):
    site = out / mode; site.mkdir()
    lowered = site / 'lowered.vive'
    invoke(site, 'emit', [repo/'surface/vive', 'emit-core-export', fixture/'larger_roundtrip.vive',
                          '--entry', 'larger', '--calls', mode, '--core-library', core/'std/owned_vector.vive',
                          '--lake', lake, '--core-query', 'compiled', '--output', lowered])
    ref = load_rows(invoke(site, 'reference', [lake, 'env', 'lean', '--run', fixture/'Reference.lean', lowered, *operands]))
    assert all(row['elements_held'] == 0 and row['fault'] is None for row in ref)
    invoke(site, 'unit.c', [core/'.lake/build/bin/nativeC', 'export', lowered, 'surface_export', 'vive_vector'])
    shutil.copyfile(fixture/'observer.c', site/'observer.c')
    profiles = {'gcc':[args.gcc, '-O2'], 'clang':[args.clang, '-O2']}
    if mode == 'shared':
        sanitize = [args.clang, '-O1', '-fsanitize=address,undefined', '-fno-omit-frame-pointer']
        if args.sanitizer_resource_dir:
            sanitize += ['-resource-dir', args.sanitizer_resource_dir]
        profiles['sanitized'] = sanitize
    for name, compiler in profiles.items():
        binary = site/(name+'.run')
        invoke(site, name+'.build', [*compiler, '-std=c11', '-I', core/'runtime', site/'observer.c', '-o', binary])
        rows = load_rows(invoke(site, name+'.jsonl', [binary], tape))
        for native, reference in zip(rows, ref):
            assert native['allocation_attempts'] == reference['allocation_attempts']
            assert native['live_blocks'] == 0 and native['successful_allocations'] == native['released_blocks']
        if name == 'sanitized':
            assert not (site/(name+'.jsonl.stderr')).read_bytes()
    counts[mode] = {'cases': len(cases), 'reference': len(ref), 'native_profiles': list(profiles),
                    'native': len(cases)*len(profiles)}
(out/'results.json').write_text(json.dumps(counts, indent=2)+'\n')
print(json.dumps(counts))
