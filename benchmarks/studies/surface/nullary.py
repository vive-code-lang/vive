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
from benchmarks.studies.surface.core_export import core_exporter
from benchmarks.studies.defradb.fifo_build import git_archive

ISSUER = 'e0a6a02a1bd6975d5dd233d64f0fa444590d3cd9'
FRONTENDS = {'before': 'e90a99b951bbee6adf00c0a49b50889f91ea4ede',
             'after': 'f6fff5c41dcc80c1c48f0bf4797a186c736d6af3'}
RECONCILED = '493e9bd09410dbf79d7868d8b5aee9b18355fb28'
POLICY = 'ports/defradb/surface/doc_stream_action.vive'


def compile_text(compiler, label, c, core, directory):
    obj = directory/f'{c.stem}-{label}.o'
    text = obj.with_suffix('.text')
    subprocess.run([compiler, '-std=c11', '-O2', '-I', core/'runtime', '-c', c, '-o', obj], check=True)
    subprocess.run(['objcopy', '-O', 'binary', '--only-section=.text', obj, text], check=True)
    return text.read_bytes()


def measure(work, args):
    issuer = RECONCILED if args.reconciled else ISSUER
    frontends = dict(FRONTENDS, after=RECONCILED) if args.reconciled else FRONTENDS
    core, exporter = core_exporter(args, issuer, "nullary", ROOT)
    rows, first_text = [], {}
    tools = dict(clang=args.clang, gcc=args.gcc)
    evidence = ROOT/'docs/spec/results'
    archived = (json.loads((evidence/'surface-nullary-reconciled.json').read_text())['comparison']['results']
                if args.reconciled else json.loads((evidence/'surface-nullary-inputs.json').read_text())['pool']['value-83'])
    for arm, revision in frontends.items():
        directory = work/arm
        if args.sources:
            directory.mkdir(parents=True, exist_ok=True)
            frontend = args.sources/revision[:9]
        else:
            git_archive(ROOT, revision, directory, 'surface', POLICY)
            frontend = directory
        for strategy in ('inline', 'shared'):
            ir, c = directory/f'{strategy}.vive', directory/f'{strategy}.c'
            subprocess.run([sys.executable, frontend/'surface/vive', 'emit-core-export',
                            frontend/POLICY, '--entry', 'doc_stream_action', '--calls', strategy,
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
                for name, compiler in tools.items():
                    code = compile_text(compiler, name, c, core, directory)
                    previous = first_text.setdefault((strategy, name), code)
                    archived_bytes = archived[arm][strategy]['machine_text'][name]['bytes']
                    row['machine_text'][name] = dict(bytes=len(code), equal_to_before=previous == code,
                                                     archived_bytes=archived_bytes, matches_archived_extent=len(code) == archived_bytes)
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
    compilers = {name: subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]
                 for name, compiler in tools.items()} if args.machine_text else {}
    return dict(study=('surface-nullary-reconciled-artifacts' if args.reconciled else 'surface-nullary-artifacts'),
                core_revision=issuer, frontends=frontends, policy=POLICY,
                host=platform.machine(), compilers=compilers, rows=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reconciled', action='store_true', help='replay the independent 493e9bd09 comparison')
    parser.add_argument('--sources', type=Path, help='optional prepared Surface trees keyed by nine-character revision')
    parser.add_argument('--issuer-core', type=Path, help=f'prepared Core checkout built from {ISSUER}')
    parser.add_argument('--lake', help='Lean 4.19 Lake binary for the cached historical issuer')
    parser.add_argument('--cache', type=Path, default=ROOT/'.research-cache/benchmarks/core-footprints')
    parser.add_argument('--machine-text', action='store_true', help='compile the original Linux GCC and Clang .text arms')
    parser.add_argument('--gcc', default='gcc')
    parser.add_argument('--clang', default='clang')
    parser.add_argument('--artifacts', type=Path, help='retain each emitted Core, C, object and text section')
    args = parser.parse_args()
    if args.machine_text and not all(shutil.which(tool) for tool in (args.clang, args.gcc, 'objcopy')):
        parser.error('--machine-text requires Linux Clang, GCC and objcopy')
    if args.artifacts:
        args.artifacts.mkdir(parents=True, exist_ok=True)
        result = measure(args.artifacts, args)
    else:
        with TemporaryDirectory(prefix='vive-nullary-policy-') as scratch:
            result = measure(Path(scratch), args)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
