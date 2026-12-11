# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Inspect tracked standalone inputs without leaving a report in the checkout."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import nullcontext
import json
from pathlib import Path
import subprocess

CORE = Path(__file__).resolve().parents[1]


def reader(args):
    """Choose the checkout target and its argument prefix."""
    match args:
        case [_, '--recursive', *options] if '--typing' in options:
            return 'vive', 'coverage'
        case [path, '--typing'] | [path, _, '--waits']:
            file = Path(path)
            if file.suffix not in ('.toml', '.vpkg') and not file.is_dir():
                return 'vive', 'coverage'
    return ('viveCoverage',)


def survey(file, mode):
    target, *prefix = reader([file, mode])
    run = subprocess.run([CORE / '.lake/build/bin' / target, *prefix, file, mode], capture_output=True, text=True)
    if run.returncode:
        return {'file': str(file), 'exit': run.returncode, 'error': run.stderr.strip()}
    return {'file': str(file), 'exit': 0, **json.loads(run.stdout)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--typing', action='store_true', help='check open declarations once per file')
    parser.add_argument('--report', type=Path, help='write per-file results and diagnostics as JSON lines')
    args = parser.parse_args()
    paths = subprocess.check_output(['git', '-C', args.directory, 'ls-files', '-z', '--', '*.vive'], text=True)
    files = [args.directory / f for f in paths.split('\0') if f]
    totals, proofs = Counter(), defaultdict(Counter)
    # A source may be a rejection fixture or depend on a package's selected imports.
    # Preserve its exit and diagnostic independently of successful entry queries.
    mode = '--typing' if args.typing else '--entries'
    with args.report.open('w') if args.report else nullcontext() as output, ThreadPoolExecutor() as workers:
        for job in as_completed(workers.submit(survey, file, mode) for file in files):
            result = job.result()
            if output:
                output.write(json.dumps(result, separators=(',', ':')) + '\n')
            if result['exit']:
                totals['unavailable' if result['exit'] == 1 else 'failed'] += 1
            elif args.typing:
                totals[result['typing']['status']] += 1
            elif result['exports']:
                totals['withEntries'] += 1
                for export in result['exports']:
                    for kind, claim in export['proofs'].items():
                        proofs[kind][claim['status']] += 1
            else:
                totals['noConcreteEntry'] += 1
    print(json.dumps({'files': len(files), 'queries': totals, 'proofs': proofs}, indent=2, sort_keys=True))
    return int(bool(totals['failed']))


if __name__ == '__main__':
    raise SystemExit(main())

