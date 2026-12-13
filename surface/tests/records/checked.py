"""Replay recorded scalar observations of private compound values."""
import json

from surface.tests.fixtures.packages import workspace
from surface.tests.numeric.exports import check_exports, workers
from surface.tools.native_frontend import request


def replay(test, source, tapes):
    entries = [entry for names in tapes.values() for entry in names.values()]
    with workspace() as work:
        lib = workers(work, source, entries)
        for file, selectors in tapes.items():
            for row in json.loads((source.parent / file).read_text())['behaviors']:
                entry = selectors[row['accepted']]
                n, flag = row['inputs']
                expected = row['expected'].get('value')
                args = [n, bool(flag)]
                with test.subTest(row=row['id']):
                    observed = request('run', path=source, entry=entry, inputs=args)['observation']
                    status = 'err' if expected is None else 'ok'
                    test.assertEqual(observed, {'status': status, 'result': expected})
                    check_exports(test, lib, entry, args, [] if expected is None else [expected])
