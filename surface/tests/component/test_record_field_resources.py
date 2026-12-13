"""A field replacement calls its effectful worker once and settles its owners."""
import json
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.fixtures.packages import ROOT, workspace
from surface.tests.numeric.exports import check_exports, workers
from surface.tools.native_frontend import Diagnostic, request

SOURCE = ROOT / 'surface/tests/records/field-resources/owners.vive'
CASES = json.loads(SOURCE.with_name('CASES.json').read_text())
UPDATE = 'state.pair = tick(edit buf, Item(n), flag)?'


def inputs(row):
    n, flag, *flow = row['inputs']
    return [n, bool(flag), *flow]


class RecordFieldResources(unittest.TestCase):
    def test_borrow_and_consumption_on_a_field_rhs(self):
        with workspace() as work:
            lib = workers(work, SOURCE, ['run', 'consumed'])
            for row in CASES['histories']:
                with self.subTest(row=row['id']):
                    entry = row.get('entry', 'run')
                    actual = request('run', path=SOURCE, entry=entry, inputs=inputs(row))
                    words = row['expected']['words']
                    expected = dict(status='ok', result=words[0]) if words else dict(status='err', result=None)
                    self.assertEqual(actual['observation'], expected)
                    check_exports(self, lib, entry, inputs(row), words)

    def test_growth_refusal_still_settles_an_empty_buffer(self):
        check_calls(SOURCE, [Call('run', (7, True, 1), 0, deny=0, attempts=1)], ROOT / 'core')

    def test_duplicate_push_changes_the_result(self):
        fault = CASES['admitted_fault']
        row = next(r for r in CASES['histories'] if r['id'] == fault['case'])
        with workspace() as work:
            path = work / SOURCE.name
            text = SOURCE.read_text().replace(UPDATE, 'extra := tick(edit buf, Item(n), flag)?\n  ' + UPDATE)
            path.write_text(text)
            lib = workers(work, path, ['run'])
            check_exports(self, lib, 'run', inputs(row), fault['manual_fault_words'])

    def test_consumed_owner_cannot_supply_a_later_update(self):
        source = SOURCE.read_text().replace('state.pair = finish(move buf, item, flag)?',
                                           'state.pair = finish(move buf, item, flag)?\n  ' + UPDATE)
        with self.assertRaisesRegex(Diagnostic, 'buf'):
            request('check', path=SOURCE, source=source)
