"""Native statement-entry ownership against the independent preimplementation oracle."""
import unittest

from surface.tests.native import Diagnostic
from surface.tests.component.custody_support import ORACLE, SOURCE, SourceFixture


class CustodyEntries(SourceFixture):
    def assert_bindings(self, actual, labels):
        self.assertEqual(len(actual), len(labels))
        for binding, label in zip(actual, labels):
            self.assert_binding(binding, label)

    def test_eleven_independent_statement_entry_states(self):
        report = self.sites()
        for case in ORACLE['accepted']:
            with self.subTest(case=case['id']):
                site = self.select(report, case['select'])
                self.assertEqual(site['core_admission'], 'not-run')
                self.assert_bindings(site['live'], case['live'])
                self.assert_bindings(site['function_return_requires'], case.get('function_return_requires', []))
                if case['loop'] is None:
                    self.assertIsNone(site['loop'])
                else:
                    expected = ORACLE['loops'][case['loop']]
                    loop = site['loop']
                    self.assertEqual(loop['kind'], expected['kind'])
                    self.assertEqual(loop['site']['function'], self.function_ref(expected['function']))
                    self.assertEqual(loop['site']['ordinal'], expected['statement'])
                    self.assertEqual(loop['site']['head_span'], expected['head_span'])
                    self.assert_bindings(loop['entry_requires'], expected['entry_requires'])
                for name, label in case.get('name_resolution', {}).items():
                    self.assert_binding(site['name_resolution'][name], label)
                if 'trap_duty' in case:
                    duties = site['trap_duty']
                    self.assertEqual(len(duties), len(case['trap_duty']))
                    for actual, expected in zip(duties, case['trap_duty']):
                        self.assert_binding(actual['owner'], expected['owner'])
                        self.assertEqual(actual['action'], expected['action'])
                        if 'authority' in expected:
                            self.assertEqual(actual['authority'], expected['authority'])
                if case['id'] == 'A04':
                    self.assert_bindings(site['bindings'], case['required_binding_records'])
                    self.assertNotEqual(site['live'][0], site['visible']['h'])

    def test_three_semantic_refusals_precede_any_site_report(self):
        for name in ('R01', 'R02', 'R03'):
            case = next(row for row in ORACLE['refused'] if row['id'] == name)
            lines = list(ORACLE['fixtures']['client.vive'])
            mutation = case['mutate']
            if 'insert_before_line' in mutation:
                lines.insert(mutation['insert_before_line']-1, mutation['text'])
            elif 'replace_line' in mutation:
                lines[mutation['replace_line']-1] = mutation['text']
            else:
                old, new = mutation['all_source_occurrences']
                lines = [line.replace(old, new) for line in lines]
            with self.subTest(case=name), self.assertRaises(Diagnostic) as error:
                self.sites('\n'.join(lines)+'\n', retained=name == 'R02')
            self.assertEqual(error.exception.code, case['expected_code'])

    def test_error_in_later_helper_discards_earlier_entry_state(self):
        before, helper = SOURCE.split('relay(edit h:Reader)')
        broken = before + 'relay(edit h:Reader)' + helper.replace('return Ok(0);', 'done := close_reader(h)?; return Ok(0);')
        with self.assertRaises(Diagnostic) as error:
            self.sites(broken)
        self.assertEqual(error.exception.code, 'S_RESOURCE')
        healthy = self.select(self.sites(), 'open-ok')
        self.assert_bindings(healthy['live'], ['run.owner'])

    def test_collection_preserves_api_and_repeated_observations(self):
        before = self.checked().api()
        report = self.sites()
        self.assertEqual(self.checked().api(), before)
        self.assertEqual(self.sites(), report)
        self.assertEqual(set(self.select(report, 'open-ok')['domains']), {'Total', 'Code'})


if __name__ == '__main__':
    unittest.main()
