"""Fault alpha-renaming cannot weaken the independently frozen source anchor."""
from importlib import import_module
import unittest

runtime = import_module('surface.tests.libraries.word-spans.run_runtime')


class WordSpanFaultAnchors(unittest.TestCase):
    def setUp(self):
        self.row = dict(id='fault', source=dict(outcome='fault', payload=[]),
                        fault_anchor=dict(procedure='fault_read', line=15))
        self.shape = dict(result_kind='tagged')
        self.site = dict(entry='surface_export', source_procedure='fault_read',
                         procedure='__vive_proc_1', location='/provider.vive:15')

    def test_checked_rename_keeps_exact_frozen_source_location(self):
        result = runtime.expected_reference(self.row, self.shape, '/provider.vive', [self.site])
        self.assertEqual(result['fault'], "/provider.vive:15: fault in procedure '__vive_proc_1'")
        self.assertEqual((result['ok'], result['words']), (False, []))

    def test_wrong_source_entry_procedure_or_line_is_rejected(self):
        for field, value in [('entry','another'), ('source_procedure','other'),
                             ('location','/other.vive:15'), ('location','/provider.vive:16')]:
            with self.subTest(field=field, value=value), self.assertRaises(RuntimeError):
                runtime.expected_reference(self.row, self.shape, '/provider.vive', [{**self.site, field:value}])

    def test_missing_or_ambiguous_checked_identity_is_rejected(self):
        for sites in ([], [self.site, self.site], [{**self.site, 'procedure':''}]):
            with self.subTest(sites=sites), self.assertRaises(RuntimeError):
                runtime.expected_reference(self.row, self.shape, '/provider.vive', sites)

    def test_missing_frozen_anchor_is_rejected(self):
        with self.assertRaises(RuntimeError):
            runtime.expected_reference({k:v for k,v in self.row.items() if k!='fault_anchor'},
                                       self.shape, '/provider.vive', [self.site])

    def test_ordinary_refusal_stays_a_source_error_without_fault(self):
        row = dict(id='error', source=dict(outcome='err', payload=[7]))
        result = runtime.expected_reference(row, self.shape, '/provider.vive', [self.site])
        self.assertEqual((result['ok'], result['words'], result['fault']), (True, [0,7], None))


if __name__ == '__main__':
    unittest.main()
