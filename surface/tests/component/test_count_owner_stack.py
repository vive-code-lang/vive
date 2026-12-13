"""Reference and foreign histories for four owners live across a counted loop."""
import json
import unittest

from surface.tests.fixtures.compound_scopes import SOURCE, compare, native_observer, observers
from surface.tests.fixtures.packages import workspace

HERE = SOURCE.parent / 'count-four'


def program():
    return (HERE / 'current.vive').read_text().replace('../compound-failure-scopes/', '')


def stage(work, body):
    provider = work / 'provider.vive'
    provider.write_bytes((SOURCE / provider.name).read_bytes())
    path = work / 'entry.vive'
    path.write_text(body)
    return path, provider


def replay(test, body):
    entries = observers('run', '', ('Count', 'Mode'))
    entries = entries.replace('run_keep(', 'run(').replace('run_replace(', 'run(')
    with workspace() as work:
        path, provider = stage(work, body + entries)
        binary = native_observer(work, path, provider)
        for file in ('CASES.json', 'scopes/ADDITIVE-CASES.json'):
            for row in json.loads((HERE / file).read_text())['cases']:
                with test.subTest(case=row['id']):
                    compare(test, path, binary, row, 'keep', row['expected'])


class CountOwnerStack(unittest.TestCase):
    def test_early_return_closes_four_live_owners(self):
        replay(self, program())
