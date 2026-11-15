"""Source admission checks; numerical behavior comes from the frozen packet."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared


HERE = Path(__file__).resolve().parents[1] / 'records/field-replacement'


class RecordFieldReplacement(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / 'source.vive'
        self.source = (HERE / 'source.vive').read_text()
        self.path.write_text(self.source)

    def reject(self, source, code):
        self.path.write_text(source)
        with self.assertRaises(Diagnostic) as caught:
            load(self.path)
        self.assertEqual(caught.exception.code, code)

    def test_all_frozen_entries_keep_exact_word_layouts_in_both_emitters(self):
        checked = load(self.path)
        packet = json.loads((HERE / 'CASES.json').read_text())
        self.assertEqual(len(packet['cases']), 10)
        for entry, layout in packet['entry_layouts'].items():
            with self.subTest(entry=entry):
                plan = checked.api(entry)['functions'][entry]['native_words']
                self.assertEqual(plan['parameters'], layout['parameters'])
                self.assertEqual(plan['result_words'], layout['result_words'])
                self.assertEqual(len(plan['input_formals']), layout['input_words'])
                self.assertTrue(Emitter(checked).program_export(entry)[0])
                self.assertTrue(emit_shared(checked, entry)[0])

    def test_field_must_exist(self):
        self.reject(self.source.replace('value.left =', 'value.absent ='), 'S_TYPE')

    def test_root_must_be_a_record(self):
        self.reject(self.source.replace('value.left =', 'amount.left =', 1), 'S_TYPE')

    def test_same_width_record_nominals_do_not_substitute(self):
        self.reject(self.source.replace('value.pair = changed;',
                                       'value.pair = Tight(1,true);'), 'S_TYPE')

    def test_bool_field_rejects_numeric_replacement(self):
        self.reject(self.source.replace('value.ready = !value.ready;',
                                       'value.ready = value.raw;'), 'S_TYPE')

    def test_nested_assignment_path_has_no_implicit_place_authority(self):
        self.reject(self.source.replace('value.pair = changed;',
                                       'value.pair.left = amount;'), 'S_UNSUPPORTED')

    def test_record_input_is_still_inferred_from_callers(self):
        self.path.write_text(self.source.replace('mutate(value:Pair,amount:S)',
                                                'mutate(value,amount:S)'))
        checked = load(self.path)
        self.assertTrue(emit_shared(checked, 'helper')[0])

    def test_replacement_does_not_infer_a_root_record_from_its_field(self):
        self.path.write_text(self.source + '\nunused(value)->S {value.left=1;return 0;}\n')
        with self.assertRaises(Diagnostic) as caught:
            load(self.path)
        self.assertEqual(caught.exception.code, 'S_INFERENCE')

    def test_readonly_graph_does_not_gain_record_write_authority(self):
        source = ('module readonly_field; domain N=0..9; record P{x:N;} '
                  'pub run(view bytes:Bytes)->N {p:=P(1);p.x=2;return p.x;}')
        with self.assertRaises(Diagnostic) as caught:
            Checked(source, source_profile=SourceProfile.READONLY_BYTES)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
