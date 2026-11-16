"""Native authored identities against the independent, hand-located custody oracle."""
import unittest

from surface.tests.component.custody_support import ORACLE, SOURCE, SourceFixture


class AuthoredSites(SourceFixture):
    def test_all_literal_function_binding_and_statement_ids(self):
        report = self.sites()
        self.assertEqual(len(report['functions']), 6)
        for name in ORACLE['functions']:
            self.assertIn(self.function_ref(name), report['functions'])
        for label, expected in ORACLE['bindings'].items():
            matches = [row for row in report['bindings']
                       if row['function'] == self.function_ref(expected['function'])
                       and row['name_span'] == expected['span']]
            self.assertEqual(len(matches), 1, label)
            self.assert_binding(matches[0], label)
        for name in ORACLE['selections']:
            self.select(report, name)

    def test_scope_visibility_is_before_binding_and_after_branch_scope(self):
        report = self.sites()
        def visible(name):
            return self.select(report, name)['visible']
        self.assertNotIn('total', visible('open-ok'))
        self.assertNotIn('i', visible('count-preheader'))
        self.assertNotIn('i', visible('idle-preheader'))
        self.assert_binding(visible('shadow-continue')['h'], 'run.shadow')
        self.assert_binding(visible('read-err-retained')['h'], 'run.owner')
        self.assert_binding(visible('read-err-retained')['i'], 'run.index')
        self.assertNotIn('i', visible('close-err-consumed'))

    def test_spans_track_the_authored_source_across_requests(self):
        original = self.sites()
        moved = self.sites('// header é\n' + SOURCE)
        for previous, actual in zip(original['functions'], moved['functions'], strict=True):
            self.assertEqual((previous['name'], previous['ordinal']), (actual['name'], actual['ordinal']))
            start, column, end, stop = previous['name_span']
            self.assertEqual(actual['name_span'], [start+1, column, end+1, stop])
        for previous, actual in zip(original['statements'], moved['statements'], strict=True):
            self.assertEqual((previous['kind'], previous['ordinal']), (actual['kind'], actual['ordinal']))
            start, column, end, stop = previous['head_span']
            self.assertEqual(actual['head_span'], [start+1, column, end+1, stop])


if __name__ == '__main__':
    unittest.main()
