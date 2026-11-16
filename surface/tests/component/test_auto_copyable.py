"""Independent selected-strategy controls over already admitted copyable graphs."""
import json
from pathlib import Path
import unittest

from surface.tests.native import auto_export, check, export, load

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/build/auto-copyable'


class AutoCopyable(unittest.TestCase):
    def test_six_frozen_selections_exactly_reuse_selected_emitter(self):
        cases = json.loads((HERE / 'CASES.json').read_text())['cases']
        self.assertEqual(len(cases), 6)
        for row in cases:
            source = HERE / row['source'] if (HERE / row['source']).is_file() else ROOT / row['source']
            with self.subTest(case=row['id']):
                checked = load(source)
                core, mapping, decision = auto_export(checked, row['entry'])
                self.assertEqual(decision, row['call_selection'])
                explicit = export(checked, row['entry'], calls=decision['selected'])
                self.assertEqual((core, mapping), explicit)

    def test_each_reachable_root_reports_its_frozen_capped_count(self):
        source = (HERE / 'records.vive').read_text()
        expected = json.loads((HERE / 'SOURCES.json').read_text())['record_occurrences']
        for entry, row in expected.items():
            with self.subTest(entry=entry):
                # Select the private intermediate as an entry without changing its body.
                text = source if entry in ('shallow', 'deep') else source.replace(
                    '\n' + entry + '(', '\npub ' + entry + '(', 1)
                _, _, decision = auto_export(check(text), entry)
                self.assertEqual(decision['expansions_capped'], row['capped'])

    def test_loop_trip_count_is_not_compile_time_call_multiplicity(self):
        checked = load(ROOT / 'surface/tests/numeric/signed/counts/source.vive')
        for entry, count in [('helper', 2), ('control', 1)]:
            with self.subTest(entry=entry):
                self.assertEqual(auto_export(checked, entry)[2]['expansions_capped'], count)

    def test_reused_physical_oracles_keep_their_original_words(self):
        for row in json.loads((HERE / 'CASES.json').read_text())['cases']:
            source, identity = row['reused_from'].split('#')
            original = next(c for c in json.loads((ROOT / source).read_text())['cases'] if c['id'] == identity)
            self.assertEqual(row['physical_inputs'], original['physical_inputs'])
            self.assertEqual(row['expected']['physical_words'], original['expected']['physical_words'])

    def test_native_producer_adoption_keeps_existing_auto_selection(self):
        # The original #421 S_ENTRY forecast remains in its historical revision.
        # #425 grants this pure scalar-input producer, not authority from planning.
        checked = load(ROOT / 'surface/tests/numeric/signed/outcomes/source.vive')
        core, mapping, decision = auto_export(checked, 'record_boundary')
        self.assertEqual(decision, dict(selected='inline', reason='within-budget',
                                        expansions_capped=2))
        self.assertEqual((core, mapping), export(checked, 'record_boundary'))
        self.assertEqual(checked.api('record_boundary')['functions']['record_boundary']
                         ['native_words']['result_words'], 3)


if __name__ == '__main__':
    unittest.main()
