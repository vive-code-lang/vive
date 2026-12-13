"""A fallible field update preserves the snapshot and publishes only on success."""
import json
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.fixtures.packages import ROOT, workspace
from surface.tests.numeric.exports import check_exports, workers
from surface.tools.native_frontend import Diagnostic, request

HERE = ROOT / 'surface/tests/records/field-scopes'
SOURCE = HERE / 'updates.vive'
PACKET = json.loads((HERE / 'CASES.json').read_text())
UPDATE = 'state.left = read(edit owner,force)?'


class RecordFieldScopes(unittest.TestCase):
    def replay(self, path, lib, row, words):
        n, force, flow = row['physical_inputs']
        inputs = [n, bool(force), flow]
        result = request('run', path=path, entry=row['entry'], inputs=inputs)['observation']
        if words:
            tag, value = words
            self.assertEqual(result, dict(status='ok', result=dict(tag=['Ok', 'Err'][tag], payload=[value])))
        else:
            self.assertEqual(result, dict(status='err', result=None))
        check_exports(self, lib, row['entry'] + '_words', row['physical_inputs'], words, width=2)

    def test_saved_fields_and_cleanup_on_both_exits(self):
        with workspace() as work:
            lib = workers(work, SOURCE, ['keep_words', 'replace_words'])
            for row in PACKET['cases']:
                with self.subTest(row=row['id']):
                    self.replay(SOURCE, lib, row, row['expected']['physical_words'])

    def test_refused_growth_precedes_the_checked_narrowing(self):
        calls = [Call(entry, (7, 0, 1), [1, 0], deny=0, attempts=1)
                 for entry in ('keep_words', 'replace_words')]
        check_calls(SOURCE, calls, ROOT / 'core')

    def test_field_assignment_requires_the_success_type(self):
        for old, new, reason in [('state.left = read', 'state.ready = read', 'expected Item, found bool'),
                                 ('state.pair = read_pair', 'state.pair = read', 'expected Item, found Pair')]:
            with self.subTest(new=new), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=SOURCE, source=SOURCE.read_text().replace(old, new))

    def test_nested_read_and_duplicate_pop_have_distinct_outcomes(self):
        fault = PACKET['admitted_fault']
        row = next(r for r in PACKET['cases'] if r['id'] == fault['case_id'])
        source = SOURCE.read_text()
        public = request('api', path=SOURCE, entry='keep')
        for update, words in [
            ('state.left = Item(read(edit owner,force)?)', fault['unchanged_expected_words']),
            ('ignored := read(edit owner,false)?\n  ' + UPDATE, fault['manual_mutant_words']),
        ]:
            with self.subTest(update=update), workspace() as work:
                path = work / SOURCE.name
                path.write_text(source.replace(UPDATE, update))
                self.assertEqual(request('api', path=path, entry='keep'), public)
                self.replay(path, workers(work, path, ['keep_words']), row, words)
