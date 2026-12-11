"""Source admission checks; numerical behavior comes from the frozen packet."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, check, export, load
from surface.tools.native_frontend import request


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
                self.assertTrue(export(checked, entry)[0])
                self.assertTrue(export(checked, entry, calls="shared")[0])

    def test_numeric_updates_preserve_grouping_and_domain_checks(self):
        program = check("""module updates;
            pub domain Count = 0..99;
            pub domain Word = 0..18446744073709551615;
            record Row { total:Count; }
            pub grouped(x:Count,y:Count)->Count {
                row := Row(x);
                row.total -= y + 1;
                x += row.total;
                return x;
            }
            pub shifted(x:Word,k:Count)->Word { x <<%= k; return x; }
            pub step(x:Count,y:Count)->Count {
                row := Row(y);
                row.total--;
                x++;
                return x - row.total;
            }
        """)
        for entry, inputs, expected in [
            ('grouped', [8, 3], {'status': 'ok', 'value': 12}),
            ('grouped', [2, 2], {'status': 'trap'}),
            ('shifted', [4, 66], {'status': 'ok', 'value': 16}),
            ('step', [7, 3], {'status': 'ok', 'value': 6}),
            ('step', [7, 0], {'status': 'trap'}),
            ('step', [99, 3], {'status': 'trap'}),
        ]:
            with self.subTest(entry=entry, inputs=inputs):
                result = request('run', **program.fields, entry=entry, inputs=inputs)
                self.assertEqual(result['observation'], expected)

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
        self.assertTrue(export(checked, 'helper', calls="shared")[0])

    def test_replacement_does_not_infer_a_root_record_from_its_field(self):
        self.path.write_text(self.source + '\nunused(value)->S {value.left=1;return 0;}\n')
        with self.assertRaises(Diagnostic) as caught:
            load(self.path)
        self.assertEqual(caught.exception.code, 'S_INFERENCE')

    def test_readonly_bytes_allow_replacing_a_local_record_field(self):
        source = ('module readonly_field; domain N=0..9; record P{x:N;} '
                  'pub run(view bytes:Bytes)->N {p:=P(1);p.x=2;return p.x;}')
        check(source, source_profile='readonly-bytes')
