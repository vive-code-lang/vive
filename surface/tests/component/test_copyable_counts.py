"""Frozen copyable loop state, nominal boundaries and automatic-plan composition."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import auto_export, Diagnostic, export, load

HERE = Path(__file__).resolve().parents[1] / 'numeric/signed/copyable-counts'


class CopyableCounts(unittest.TestCase):
    def test_eight_histories_keep_independent_entry_word_widths(self):
        packet = json.loads((HERE / 'CASES.json').read_text())
        self.assertEqual(len(packet['cases']), 8)
        checked = load(HERE / 'source.vive')
        for entry, layout in packet['entry_layouts'].items():
            with self.subTest(entry=entry):
                width = checked.functions[entry]['result_width']
                self.assertEqual(width, layout['result_words'])
                for calls in ('inline', 'shared'):
                    core, mapping = export(checked, entry, calls=calls)
                    self.assertTrue(mapping)
                    self.assertIn('return err', core)
        api = checked.api('records')
        self.assertEqual(api['record_words']['copyable_counts.State'],
                         [['value', 0, 1], ['raw', 1, 1], ['ready', 2, 1]])
        self.assertEqual(api['functions']['records']['native_words']['parameters'],
                         packet['entry_layouts']['records']['parameters'])

    def test_static_controls_and_record_producer_adoption(self):
        checked = load(HERE / 'source.vive')
        for row in json.loads((HERE / 'NEGATIVES.json').read_text())['cases']:
            if 'source_path' in row:
                self.assertEqual(row['id'], 'record-bearing-outcome-native-still-excluded')
                self.assertEqual(row['expected_code'], 'S_ENTRY')  # #425 producer-only adoption.
                for calls in ('inline', 'shared'):
                    core, mapping = export(checked, row['entry'], calls=calls)
                    self.assertTrue(core); self.assertTrue(mapping)
                self.assertEqual(checked.api(row['entry'])['functions'][row['entry']]['native_words']['result_words'], 4)
            else:
                with tempfile.TemporaryDirectory() as temporary:
                    path = Path(temporary) / 'source.vive'; path.write_text(row['source'])
                    with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                        load(path)
                    self.assertEqual(caught.exception.code, row['expected_code'])

    def test_three_source_only_adoptions_are_not_new_native_histories(self):
        rows = json.loads((HERE / 'ADOPTION.json').read_text())['source_only_adoptions']
        self.assertEqual(len(rows), 3)
        for row in rows:
            with tempfile.TemporaryDirectory() as temporary:
                path = Path(temporary) / 'source.vive'; path.write_text(row['source'])
                checked = load(path)
                export(checked, 'run'); export(checked, 'run', calls='shared')

    def test_existing_auto_planner_reuses_inline_without_new_authority(self):
        checked = load(HERE / 'source.vive')
        for entry, count in [('records', 1), ('results', 1), ('named', 1), ('wrapper', 2)]:
            with self.subTest(entry=entry):
                core, mapping, decision = auto_export(checked, entry)
                self.assertEqual(decision, dict(selected='inline', reason='within-budget', expansions_capped=count))
                self.assertEqual((core, mapping), export(checked, entry))


if __name__ == '__main__':
    unittest.main()
