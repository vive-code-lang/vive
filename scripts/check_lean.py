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
    parser.add_argument('--with-core', action='store_true',
                        help='include every Core module in the same kernel replay')
    args = parser.parse_args()

    lake = lake_for(PROJECT, os.environ.get('LAKE'))
    env = os.environ.copy()
    if os.path.dirname(lake):
        lake = os.path.abspath(lake)
        env['PATH'] = os.path.dirname(lake) + os.pathsep + env['PATH']

    def lean(*options):
        command = [lake, 'env', 'lean', '--error=hasSorry', *options]
        return subprocess.check_output(command, cwd=PROJECT, env=env, text=True)

    version = lean('--version').strip()
    pinned = (PROJECT / 'lean-toolchain').read_text().strip().split(':v')[-1]
    if f'(version {pinned},' not in version:
        raise SystemExit(f'Expected Lean {pinned}, found {version}')
    targets = ['ViveProofs', '@vive/Vive'] if args.with_core else []
    subprocess.run([lake, 'build', *targets], cwd=PROJECT, env=env, check=True)
    core_dir = [ROOT / 'core'] if args.with_core else []
    clients = [Path('CheckExamples.lean'), *sorted(p.relative_to(PROJECT) for p in (PROJECT / 'checks').glob('*.lean'))]
    with ThreadPoolExecutor(max_workers=len(clients)) as pool:
        replay = pool.submit(lean, '--run', 'AuditProject.lean', *core_dir)
        runs = {pool.submit(lean, client): client for client in clients}
        failed = []
        for run in as_completed(runs):
            client = runs[run]
            try:
                output = run.result()
            except subprocess.CalledProcessError as error:
                print(f'{client} exited {error.returncode}\n{error.stdout}', file=sys.stderr)
                failed.append(str(client))
            else:
                print(f'Checked {client}')
                print(output, end='')
        report = json.loads(replay.result())
    if failed:
        raise SystemExit('Failed proof clients: ' + ', '.join(sorted(failed)))

    # Lake builds modules matched by the library glob, even if an import
    # is missing from the umbrella module inspected by the audit.
    sources = [PROJECT / 'ViveProofs.lean', *sorted((PROJECT / 'ViveProofs').rglob('*.lean'))]
    expected = {'.'.join(p.relative_to(PROJECT).with_suffix('').parts) for p in sources}
    audited = set(report['modules'])
    if missing := sorted(expected - audited):
        raise SystemExit('Add missing imports to ViveProofs.lean: ' + ', '.join(missing))

    for key in ('modules', 'theorems', 'transitive_axioms'):
        report[key].sort()
    print(f"Checked {report['declarations']} declarations in {len(audited)} spec modules "
          f"({len(report['theorems'])} theorem declarations with source locations).")
    if args.with_core:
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
