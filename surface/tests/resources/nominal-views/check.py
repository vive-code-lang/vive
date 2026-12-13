#!/usr/bin/env python3
"""Check measured and tracked deque histories against the allocator observer."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))

from surface.tests.fixtures.core import collection_rows
from surface.tests.modules.observe import check_export

DATA = json.loads((HERE / 'CASES.json').read_text())


def replay(work, draft=None):
    cases = DATA['cases']
    client = work / 'source.vive'
    client.write_bytes((HERE / 'observe.vive').read_bytes())
    worker = work / 'candidate.vive'
    for name in DATA['treatments'].values():
        if draft is None:
            (work / 'policy.vive').write_bytes((HERE / 'policy.vive').read_bytes())
            worker.write_bytes((HERE / name).read_bytes())
        else:
            from scripts.migrate491.build import REVISION
            from scripts.migrate491.driver import main as migrate
            source = (HERE / name).relative_to(ROOT)
            worker.write_bytes(subprocess.check_output(['git', 'show', f'{REVISION}:{source}'], cwd=ROOT))
            options = ['--write', str(worker), '--core-library', str(draft / DATA['provider'])]
            if migrate(options, draft=draft, vive=ROOT / 'vive'):
                raise RuntimeError(f'{name} needs review')
        results = collection_rows(client, cases, entry='observe')
        for case, got in zip(cases, results, strict=True):
            assert got == case['reference_expected'], (name, case['id'], got)
        native = [([*row['inputs'], row['deny_allocation']], row['expected']) for row in cases]
        check_export(work, 'observe', DATA['native_symbol'], ROOT / DATA['observer'], native)
        print(f'PASS {name}, {len(cases)} Reference / {2 * len(cases)} native')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--migrated', action='store_true', help='migrate draft bindings to the current SDK')
    args = parser.parse_args()
    from scripts.migrate491.build import observer
    with tempfile.TemporaryDirectory() as temp:
        replay(Path(temp), observer() if args.migrated else None)
