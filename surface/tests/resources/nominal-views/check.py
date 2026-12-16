#!/usr/bin/env python3
"""Check measured and tracked deque histories against the allocator observer."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))

from surface.tests.fixtures.core import collection_rows
from surface.tests.modules.observe import check_export

DATA = json.loads((HERE / 'CASES.json').read_text())


def replay(work):
    cases = DATA['cases']
    client = work / 'source.vive'
    client.write_bytes((HERE / 'observe.vive').read_bytes())
    worker = work / 'candidate.vive'
    (work / 'policy.vive').write_bytes((HERE / 'policy.vive').read_bytes())
    for name in DATA['treatments'].values():
        worker.write_bytes((HERE / name).read_bytes())
        results = collection_rows(client, cases, entry='observe')
        for case, got in zip(cases, results, strict=True):
            assert got == case['reference_expected'], (name, case['id'], got)
        native = [([*row['inputs'], row['deny_allocation']], row['expected']) for row in cases]
        check_export(work, 'observe', DATA['native_symbol'], ROOT / DATA['observer'], native)
        print(f'PASS {name}, {len(cases)} Reference / {2 * len(cases)} native')


if __name__ == '__main__':
    argparse.ArgumentParser(description=__doc__).parse_args()
    with tempfile.TemporaryDirectory() as temp:
        replay(Path(temp))
