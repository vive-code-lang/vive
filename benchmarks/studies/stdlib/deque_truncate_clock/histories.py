"""Run the original release-order, denied-allocation, reference and storage observers."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import KINDS, issued


def worker(program, out):
    here = program / 'project/core/bench/deque-truncate'
    spec = importlib.util.spec_from_file_location('original_suffix_histories', here / 'check.py')
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    original.check(out, False)

    # The original allocation observer links the same exports and driver with malloc wrappers.
    audit = out / 'lifecycle'
    audit.mkdir()
    for executable in program.glob('suffix_*-*'):
        if executable.is_file():
            (audit / executable.name).symlink_to(executable)
    sys.path.insert(0, str(here))
    from measure import model
    from paired_lifecycle import check as check_allocations
    check_allocations(audit, here, dict(zip(KINDS, (False, True))), range(8), model,
                      'suffix', storage_counts=lambda n, mode: (1, 0))


def check(args, out):
    roles = {'fixed': ['fixed'], 'layout': ['selected'], 'runs': ['masked', 'runs']}[args.family]
    report = {}
    for role in roles:
        program = issued(args, role)
        directory = out / role
        directory.mkdir()
        result = subprocess.run([sys.executable, '-I', '-S', __file__, program, directory],
                                env=os.environ | {'CC': args.cc, 'RUSTC': args.rustc},
                                check=True, text=True, capture_output=True)
        (directory / 'stdout').write_text(result.stdout)
        (directory / 'stderr').write_text(result.stderr)
        report[role] = {'source': (program / 'project/source-revision').read_text().strip(),
                        'actual_checker': result.stdout.strip(),
                        'allocation_rows': len((directory / 'lifecycle/suffix-allocations.tsv').read_text().splitlines()) - 1,
                        'sanitized': False}
    (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))


if __name__ == '__main__':
    worker(*map(Path, sys.argv[1:]))
