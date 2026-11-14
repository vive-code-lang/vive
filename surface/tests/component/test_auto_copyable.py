"""Independent selected-strategy controls over already admitted copyable graphs."""
import json
from pathlib import Path
import unittest

from surface.compiler.call_planning import emit_auto, expansion_counts
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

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
                core, mapping, decision = emit_auto(checked, row['entry'])
                self.assertEqual(decision, row['call_selection'])
                explicit = emit_shared(checked, row['entry']) if decision['selected'] == 'shared' else Emitter(checked).program_export(row['entry'])
                self.assertEqual((core, mapping), explicit)

    def test_unused_deep_root_does_not_inflate_shallow_count(self):
        checked = load(HERE / 'records.vive')
        self.assertEqual(expansion_counts(checked, 'shallow'), {'leaf': 1, 'shallow': 2})
        deep = expansion_counts(checked, 'deep')
        expected = json.loads((HERE / 'SOURCES.json').read_text())['record_occurrences']
        for name, count in deep.items():
            self.assertEqual(count, expected[name]['capped'])

    def test_loop_trip_count_is_not_compile_time_call_multiplicity(self):
        checked = load(ROOT / 'surface/tests/numeric/signed/counts/source.vive')
        self.assertEqual(expansion_counts(checked, 'helper'), {'step': 1, 'helper': 2})
        self.assertEqual(expansion_counts(checked, 'control'), {'control': 1})

    def test_reused_physical_oracles_keep_their_original_words(self):
        for row in json.loads((HERE / 'CASES.json').read_text())['cases']:
            source, identity = row['reused_from'].split('#')
            original = next(c for c in json.loads((ROOT / source).read_text())['cases'] if c['id'] == identity)
            self.assertEqual(row['physical_inputs'], original['physical_inputs'])
            self.assertEqual(row['expected']['physical_words'], original['expected']['physical_words'])

    def test_record_bearing_outcome_still_has_no_native_entry(self):
        checked = load(ROOT / 'surface/tests/numeric/signed/outcomes/source.vive')
        with self.assertRaises(Diagnostic) as caught:
            emit_auto(checked, 'record_boundary')
        self.assertEqual(caught.exception.code, 'S_ENTRY')


if __name__ == '__main__':
    unittest.main()
