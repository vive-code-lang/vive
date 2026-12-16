#!/usr/bin/env python3
"""Check selected outcome payloads and file settlement across expression joins."""
import argparse
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))

from surface.tests.fixtures.compound_scopes import SOURCE, compare, native_observer, observers
from surface.tests.fixtures.packages import workspace

DATA = json.loads((HERE / 'CASES.json').read_text())


def stage(work, name):
    path = work / 'entry.vive'
    provider = work / 'provider.vive'
    provider.write_bytes((SOURCE / provider.name).read_bytes())
    site = (HERE / 'site.vive').read_text().replace('../compound-failure-scopes/', '')
    (work / 'site.vive').write_text(site)
    entries = observers('run', '', ('Gate', 'Gate'))
    entries = entries.replace('run_keep(', 'run(').replace('run_replace(', 'run(')
    path.write_text((HERE / name).read_text() + entries)
    return path, provider


def replay(test):
    for actor, sources in DATA['actors'].items():
        rows = [row for row in DATA['rows'] if row['actor'] == actor]
        for name in (sources['control'], sources['candidate']):
            with workspace() as work:
                path, provider = stage(work, name)
                binary = native_observer(work, path, provider)
                for row in rows:
                    with test.subTest(client=name, case=row['id']):
                        compare(test, path, binary, row, 'keep', row['native'])


if __name__ == '__main__':
    argparse.ArgumentParser(description=__doc__).parse_args()
    replay(unittest.TestCase())
    count = 2 * len(DATA['rows'])
    print(f'PASS {count} Reference / {count} native')
