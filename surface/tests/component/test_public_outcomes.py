"""Public outcome closure, nominal identity, refusals and source-bound tools."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, bind_inputs, export, load
from surface.tests.public_outcome_fixtures import CORPUS, HERE, fixture, promoted, refused
from surface.tools import context, edit

REPORT = [['Empty', []], ['Value', ['contracts.N']],
          ['Pair', ['contracts.E', 'contracts.E']],
          ['Detail', ['contracts.N', 'contracts.E', 'Bool']]]


class PublicOutcomes(unittest.TestCase):
    def test_frozen_sources_emit_all_entries(self):
        checked = load(HERE/'entry.vive')
        for entry in CORPUS['dimensions']:
            with self.subTest(entry=entry):
                export(checked, entry)
                export(checked, entry, calls="shared")

    def test_frozen_refusals_are_located(self):
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                entry = refused(directory, case)
                with self.assertRaises(Diagnostic) as caught:
                    load(entry)
                code = 'S_VISIBILITY' if case['id'] == 'public-owner-result' else case['diagnostic']
                self.assertEqual(caught.exception.code, code)
                self.assertEqual(caught.exception.token.source, case['origin'] or entry.name)
                self.assertGreater(caught.exception.token.line, 0)
                self.assertGreater(caught.exception.token.column, 0)

    def test_historical_sources_are_explicit_promotions(self):
        for case in json.loads((HERE/'promotions.json').read_text())['cases']:
            with self.subTest(case=case['id'], file=case['file']), tempfile.TemporaryDirectory() as directory:
                checked = load(promoted(directory, case))
                for name, bounds in case.get('independent_domain_fact', {}).items():
                    self.assertEqual(list(checked.observation['domains'][name]), bounds)
                export(checked, 'run'); export(checked, 'run', calls="shared")

    def test_selected_api_closes_parameter_only_types(self):
        checked = load(HERE/'entry.vive')
        api = checked.api('read')
        self.assertEqual(api['domains'], {'contracts.E':[0,3], 'contracts.N':[0,7]})
        self.assertEqual(api['sums'], {'contracts.Report':REPORT})
        self.assertEqual(api['functions'], {'read':{'parameters':[['report','contracts.Report']],
                                                  'result':'contracts.N'}})
        api = checked.api('pick')
        self.assertNotIn('sums', api)
        result = {'Result':['contracts.N','contracts.E']}
        self.assertEqual(api['functions'], {'pick':{'parameters':[['left',result],['right',result],['flag','Bool']],
                                                  'result':result}})
        api = checked.api('signal')
        self.assertEqual(api['domains'], {})
        self.assertEqual(api['sums'], {'contracts.Signal':[['Start',[]],['Stop',[]]]})
        api = checked.api()
        self.assertEqual(set(api['sums']), {'contracts.Report','contracts.Signal'})
        self.assertEqual(set(api['domains']), {'contracts.N','contracts.E'})

    def test_aliases_preserve_identity_and_tag_order_changes_api(self):
        expected = load(HERE/'entry.vive').api('read')
        with tempfile.TemporaryDirectory() as directory:
            entry = fixture(directory)
            entry.write_text(entry.read_text().replace('contracts as c;', 'contracts as z;').replace('c.', 'z.'))
            self.assertEqual(load(entry).api('read'), expected)
            path = entry.parent/'contracts.vive'
            path.write_text(path.read_text().replace('Empty, Value(N)', 'Value(N), Empty'))
            self.assertNotEqual(load(entry).api('read')['fingerprint'], expected['fingerprint'])

    def test_outcome_boundaries_refuse_standalone_execution(self):
        checked = load(HERE/'entry.vive')
        for entry in ('read', 'constant', 'signal', 'pick'):
            with self.subTest(entry=entry), self.assertRaises(Diagnostic) as caught:
                bind_inputs(checked, entry, [])
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_context_and_body_edits_keep_public_contract_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            entry = fixture(directory)
            view = context.inspect(entry, 'result', dependencies=True)
            self.assertEqual(view['sums']['contracts.Report'], REPORT)
            self.assertEqual(view['functions']['contracts.to_report']['parameters'],
                             [['result','Result[contracts.N,contracts.E]']])
            self.assertIn('match result', view['functions']['contracts.to_report']['body'])
            api = load(entry).api('identity'); before = edit.inspect(entry, 'identity')
            edit.apply(entry, 'identity', before['revision'], '{ return Empty(); }')
            self.assertEqual(load(entry).api('identity'), api)
            self.assertNotEqual(edit.inspect(entry, 'identity')['revision'], before['revision'])
            saved = entry.read_bytes()
            with self.assertRaises(edit.EditError) as caught:
                edit.apply(entry, 'identity', before['revision'], '{ return report; }')
            self.assertEqual(caught.exception.code, 'E_STALE')
            self.assertEqual(entry.read_bytes(), saved)


if __name__ == '__main__': unittest.main()
