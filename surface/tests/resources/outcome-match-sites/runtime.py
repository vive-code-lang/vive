#!/usr/bin/env python3
"""Check selected outcome payloads and file settlement across expression joins."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))

from surface.tests.fixtures.compound_scopes import SOURCE, compare, native_observer, observers
from surface.tests.fixtures.packages import workspace

DATA = json.loads((HERE / 'CASES.json').read_text())


def stage(work, name, draft=None):
    path = work / 'entry.vive'
    provider = work / 'provider.vive'
    if draft is None:
        provider.write_bytes((SOURCE / provider.name).read_bytes())
        site = (HERE / 'site.vive').read_text().replace('../compound-failure-scopes/', '')
        (work / 'site.vive').write_text(site)
        path.write_bytes((HERE / name).read_bytes())
    else:
        from scripts.migrate491.build import REVISION
        from scripts.migrate491.driver import main as migrate
        for dest, source in ((path, (HERE / name).relative_to(ROOT)), (provider, DATA['provider'])):
            dest.write_bytes(subprocess.check_output(['git', 'show', f'{REVISION}:{source}'], cwd=ROOT))
        if migrate(['--write', str(path), '--core-library', str(provider)], draft=draft, vive=ROOT / 'vive'):
            raise RuntimeError(f'{name} needs review')
    entries = observers('run', '', ('Gate', 'Gate'))
    entries = entries.replace('run_keep(', 'run(').replace('run_replace(', 'run(')
    path.write_text(path.read_text() + entries)
    return path, provider


def replay(test, draft=None):
    for actor, sources in DATA['actors'].items():
        rows = [row for row in DATA['rows'] if row['actor'] == actor]
        for name in (sources['control'], sources['candidate']):
            with workspace() as work:
                path, provider = stage(work, name, draft)
                binary = native_observer(work, path, provider)
                for row in rows:
                    with test.subTest(client=name, case=row['id']):
                        compare(test, path, binary, row, 'keep', row['native'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--migrated', action='store_true', help='migrate the draft clients and provider')
    args = parser.parse_args()
    from scripts.migrate491.build import observer
    replay(unittest.TestCase(), observer() if args.migrated else None)
    count = 2 * len(DATA['rows'])
    print(f'PASS {count} Reference / {count} native')
