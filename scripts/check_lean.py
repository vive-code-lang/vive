#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Build the Vive formal specification, replay its proofs and check the source examples."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / 'proofs' / 'lean'
sys.path.insert(0, str(ROOT))
from scripts.lean_tools import lake_for


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path, default=os.environ.get('VIVE_LEAN_REPORT') or None,
                        help='write the current audit inventory as JSON (default path from VIVE_LEAN_REPORT)')
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument('--with-core', action='store_true',
                       help='include every Core module in the same kernel replay')
    scope.add_argument('--module', nargs='+', action='extend', metavar='NAME',
                       help='replay the named Vive or ViveProofs modules and their dependencies without file clients')
    args = parser.parse_args()

    lake = lake_for(PROJECT, os.environ.get('LAKE'))
    env = dict(os.environ, VIVE_LIBRARY_ROOT=str(ROOT))
    if os.path.dirname(lake):
        lake = os.path.abspath(lake)
        env['PATH'] = os.path.dirname(lake) + os.pathsep + env['PATH']

    def run(*command):
        return subprocess.check_output([lake, 'env', *command], cwd=PROJECT, env=env, text=True)

    version = run('lean', '--version').strip()
    pinned = (PROJECT / 'lean-toolchain').read_text().strip().split(':v')[-1]
    if f'(version {pinned},' not in version:
        raise SystemExit(f'Expected Lean {pinned}, found {version}')
    if args.module:
        targets = ['proofAudit', *('+' + name for name in args.module)]
        roots = ['--module', *args.module]
        clients = []
    else:
        targets = ['ViveProofs', 'proofAudit', '@vive/Vive'] if args.with_core else []
        roots = [ROOT / 'core'] if args.with_core else []
        clients = [Path('CheckExamples.lean'), *sorted(
            p.relative_to(PROJECT) for p in (PROJECT / 'checks').glob('*.lean'))]
    subprocess.run([lake, 'build', *targets], cwd=PROJECT, env=env, check=True)
    with ThreadPoolExecutor(max_workers=len(clients) or 1) as pool:
        replay = pool.submit(run, 'proofAudit', *roots)
        runs = {pool.submit(run, 'lean', '--error=hasSorry', client): client for client in clients}
        failed = []
        for future in as_completed(runs):
            client = runs[future]
            try:
                output = future.result()
            except subprocess.CalledProcessError as error:
                print(f'{client} exited {error.returncode}\n{error.stdout}', file=sys.stderr)
                failed.append(str(client))
            else:
                print(f'Checked {client}')
                print(output, end='')
        report = json.loads(replay.result())
    if failed:
        raise SystemExit('Failed proof clients: ' + ', '.join(sorted(failed)))

    for key in ('modules', 'theorems', 'transitive_axioms'):
        report[key].sort()
    if args.module:
        report['roots'] = args.module
        sources = [PROJECT.joinpath(*m.split('.')).with_suffix('.lean') for m in report['modules']]
        if 'core' in report:
            sources.extend((ROOT / 'core').joinpath(*m.split('.')).with_suffix('.lean')
                           for m in sorted(report['core']['modules']))
        print('Selected roots: ' + ', '.join(args.module) + ' (no file clients).')
    else:
        # The library glob can build a module missing from the umbrella import.
        sources = [PROJECT / 'ViveProofs.lean', *sorted((PROJECT / 'ViveProofs').rglob('*.lean'))]
        expected = {'.'.join(p.relative_to(PROJECT).with_suffix('').parts) for p in sources}
        if missing := sorted(expected - set(report['modules'])):
            raise SystemExit('Add missing imports to ViveProofs.lean: ' + ', '.join(missing))
    if report['modules']:
        print(f"Checked {report['declarations']} declarations in {len(report['modules'])} spec modules "
              f"({len(report['theorems'])} theorem declarations with source locations).")
    if 'core' in report:
        core = report['core']
        core['modules'].sort()
        core['theorems'].sort()
        print(f"Checked {core['declarations']} declarations in {len(core['modules'])} Core modules "
              f"({len(core['theorems'])} public theorem declarations).")
    print(f"Replayed {report['kernel_declarations']} declarations through the kernel.")
    print('Transitive axioms: ' + (', '.join(report['transitive_axioms']) or 'none'))
    if args.report:
        report['status'] = 'kernel-checked'
        report['toolchain'] = version
        report['git_base'] = subprocess.check_output(
            ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
        report['source_paths'] = [str(p.relative_to(ROOT)) for p in sources]
        report['clients'] = [str((PROJECT / p).relative_to(ROOT)) for p in clients]
        args.report.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    try:
        main()
    except subprocess.CalledProcessError as error:
        if error.stdout:
            print(error.stdout, file=sys.stderr, end='')
        sys.exit(error.returncode)
