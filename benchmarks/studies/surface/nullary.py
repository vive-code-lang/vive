#!/usr/bin/env python3
"""Measure payload-free outcome dispatch at both Surface revisions and one Core issuer."""
import argparse
import json
import os
import platform
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[3]
ROOT = Path(os.environ.get('VIVE_BENCH_CHECKOUT', TOOLS)).resolve()
sys.path.insert(0, str(TOOLS))
from benchmarks.build import lake_for
from benchmarks.studies.core.footprints.objects import issuer_source
from benchmarks.studies.defradb.fifo_build import git_archive

ISSUER = 'e0a6a02a1bd6975d5dd233d64f0fa444590d3cd9'
FRONTENDS = {'before': 'e90a99b951bbee6adf00c0a49b50889f91ea4ede',
             'after': 'f6fff5c41dcc80c1c48f0bf4797a186c736d6af3'}
POLICY = 'ports/defradb/surface/doc_stream_action.vive'


def core_exporter(args):
    if args.issuer_core:
        core = args.issuer_core.resolve()
        return core, [core/'.lake/build/bin/nativeC']
    core = issuer_source('nullary', ISSUER, args.cache.resolve(), ROOT)
    native = core/'.lake/build/bin/nativeC'
    if native.is_file():
        return core, [native]
    # Interpreting the historical main needs its Lean modules, without a full native link.
    lake = lake_for(ROOT/'core', args.lake)
    imports = [line.split()[1] for line in (core/'NativeMain.lean').read_text().splitlines()
               if line.startswith('import ')]
    subprocess.run([lake, 'build', *imports], cwd=core, check=True, stdout=sys.stderr)
    return core, [lake, 'env', 'lean', '--run', 'NativeMain.lean']


def compile_text(compiler, c, core, directory):
    obj = directory/f'{c.stem}-{compiler}.o'
    text = obj.with_suffix('.text')
    subprocess.run([compiler, '-std=c11', '-O2', '-I', core/'runtime', '-c', c, '-o', obj], check=True)
    subprocess.run(['objcopy', '-O', 'binary', '--only-section=.text', obj, text], check=True)
    return text.read_bytes()


def measure(work, args):
    core, exporter = core_exporter(args)
    rows, first_text = [], {}
    archived = json.loads((ROOT/'docs/spec/results/surface-nullary-reconciled.json').read_text())['comparison']['results']
    for arm, revision in FRONTENDS.items():
        directory = work/arm
        git_archive(ROOT, revision, directory, 'surface', POLICY)
        for strategy in ('inline', 'shared'):
            ir, c = directory/f'{strategy}.vive', directory/f'{strategy}.c'
            subprocess.run([sys.executable, directory/'surface/vive', 'emit-core-export',
                            directory/POLICY, '--entry', 'doc_stream_action', '--calls', strategy,
                            '--output', ir], check=True, stdout=sys.stderr)
            generated = subprocess.check_output([*exporter, 'export', ir, 'surface_export', 'vive_nullary'],
                                                cwd=core)
            c.write_bytes(generated)
            source = ir.read_text()
            row = dict(arm=arm, surface_revision=revision, strategy=strategy,
                       core_bytes=ir.stat().st_size, c_bytes=len(generated), core_lines=len(source.splitlines()),
                       equality_tests=len(re.findall(r'(?m)^  eq ', source)),
                       labels=len(re.findall(r'(?m)^\w+:$', source)))
            row['matches_archived_source'] = all(row[name] == archived[arm][strategy][name]
                                                for name in ('core_bytes', 'c_bytes', 'labels', 'equality_tests'))
            if args.machine_text:
                row['machine_text'] = {}
                for compiler in ('clang', 'gcc'):
                    code = compile_text(compiler, c, core, directory)
                    previous = first_text.setdefault((strategy, compiler), code)
                    row['machine_text'][compiler] = dict(bytes=len(code), equal_to_before=previous == code)
            rows.append(row)
    # The two Surface editions implement the same one-output policy. The saved observer expects
    # smaller Core/C from both lowering modes and identical optimized native .text per compiler.
    for strategy in ('inline', 'shared'):
        before, after = [r for r in rows if r['strategy'] == strategy]
        if (before['equality_tests'] - after['equality_tests'], before['labels'] - after['labels']) != (4, 9):
            raise RuntimeError(f'{strategy}: historical policy shape changed')
        if before['c_bytes'] <= after['c_bytes'] or any(not v['equal_to_before']
                                                      for v in after.get('machine_text', {}).values()):
            raise RuntimeError(f'{strategy}: source or native footprint comparison changed')
    compilers = {name: subprocess.check_output([name, '--version'], text=True).splitlines()[0]
                 for name in ('clang', 'gcc')} if args.machine_text else {}
    return dict(study='surface-nullary-artifacts', core_revision=ISSUER, policy=POLICY,
                host=platform.machine(), compilers=compilers, rows=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--issuer-core', type=Path, help=f'prepared Core checkout built from {ISSUER}')
    parser.add_argument('--lake', help='Lean 4.19 Lake binary for the cached historical issuer')
    parser.add_argument('--cache', type=Path, default=ROOT/'.research-cache/benchmarks/core-footprints')
    parser.add_argument('--machine-text', action='store_true', help='compile the original Linux GCC and Clang .text arms')
    args = parser.parse_args()
    if args.machine_text and not all(shutil.which(tool) for tool in ('clang', 'gcc', 'objcopy')):
        parser.error('--machine-text requires Linux Clang, GCC and objcopy')
    with TemporaryDirectory(prefix='vive-nullary-policy-') as scratch:
        print(json.dumps(measure(Path(scratch), args), indent=2))


if __name__ == '__main__':
    main()
