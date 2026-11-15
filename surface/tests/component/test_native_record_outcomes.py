"""Independent producer word layouts; actual Core/native execution is separate."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.entry_layout import eligible
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

HERE = Path(__file__).resolve().parents[1] / 'records/native-outcomes'


class NativeRecordOutcomes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.packet = json.loads((HERE / 'CASES.json').read_text())
        cls.source = (HERE / 'source.vive').read_text()

    def test_frozen_producers_match_manual_words_fields_and_canonical_formals(self):
        checked = load(HERE / 'source.vive'); prefix = 'native_compound_packet.'
        self.assertEqual(len(self.packet['cases']), 8)
        for entry, layout in self.packet['entry_layouts'].items():
            with self.subTest(entry=entry):
                api = checked.api(entry); function = api['functions'][entry]
                canon = lambda kind: kind if kind == 'Bool' else prefix + kind
                parameters = [[name, canon(kind)] for name, kind in layout['parameters']]
                count, width = layout['input_words'], layout['result_words']
                native = dict(carrier='word-leaves-v1',
                    parameters=[[name, i, 1] for i, (name, _) in enumerate(layout['parameters'])],
                    result_words=width, input_formals=['v'+str(width+i) for i in range(count)],
                    output_formals=['v'+str(i) for i in range(width)])
                result = ({'Result': [canon(k) for k in ('Payload', 'Code')]}
                          if entry == 'produce_result' else
                          {'Result': [canon(k) for k in ('Code', 'Payload')]}
                          if entry == 'produce_reverse' else canon('Report'))
                self.assertEqual(function, dict(parameters=parameters, result=result, native_words=native))
                self.assertEqual(api['records'], {canon(k): [[name, canon(t)] for name, t in fields]
                                                 for k, fields in self.packet['records'].items()})
                self.assertEqual(api['record_words'], {canon(k): fields for k, fields in
                                                       self.packet['relative_record_words'].items()})
                wanted = {'S', 'Negative', 'U', 'Code'} | ({'Mode'} if entry == 'produce_named' else set())
                self.assertEqual(api['domains'], {canon(k): self.packet['domains'][k] for k in wanted})
                self.assertTrue(checked.functions[entry].public)
                self.assertFalse(checked.functions[entry].module_only)
        named = checked.api('produce_named')
        self.assertEqual(named['sums'], {prefix+'Report': [
            ['Empty', []], ['Have', [prefix+'Payload']],
            ['Mixed', [prefix+'Code', prefix+'Payload', 'Bool']]]})

    def test_both_emitters_allocate_the_manual_root_words_and_keep_maps(self):
        checked = load(HERE / 'source.vive')
        for entry, layout in self.packet['entry_layouts'].items():
            for shared in (False, True):
                with self.subTest(entry=entry, shared=shared):
                    core, mapping = (emit_shared(checked, entry) if shared else
                                     Emitter(checked).program_export(entry))
                    self.assertTrue(mapping)
                    self.assertIn('return err', core)
                    for i in range(layout['result_words']):
                        self.assertIn('v'+str(i)+'?:word', core)
                    self.assertTrue(all(0 < row['core_line'] <= len(core.splitlines()) for row in mapping))

    def test_three_frozen_static_actors_keep_their_exact_diagnoses(self):
        for row in self.packet['static_controls']:
            text = self.source
            for old, new in row.get('source_recipe', {}).get('replace_once', []):
                self.assertEqual(text.count(old), 1); text = text.replace(old, new, 1)
            with self.subTest(case=row['id']), tempfile.TemporaryDirectory() as directory:
                source = Path(directory) / 'source.vive'; source.write_text(text)
                if row['expected_code_forecast'] == 'S_TYPE':
                    with self.assertRaises(Diagnostic) as caught: load(source)
                    self.assertEqual(caught.exception.code, 'S_TYPE')
                else:
                    checked = load(source)
                    for emit in (lambda: Emitter(checked).program_export(row['entry']),
                                 lambda: emit_shared(checked, row['entry'])):
                        with self.assertRaises(Diagnostic) as caught: emit()
                        self.assertEqual(caught.exception.code, row['expected_code_forecast'])

    def test_compound_input_and_record_plus_outcome_input_remain_source_only(self):
        for parameter in ('value:Result[Payload,Code]', 'value:Payload'):
            text = self.source + '\npub mixed_input(' + parameter + ')->Result[Payload,Code]{return Err(0);}'
            with self.subTest(parameter=parameter), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / 'source.vive'; path.write_text(text); checked = load(path)
                self.assertTrue(checked.api('mixed_input')['functions']['mixed_input']['surface_only'])
                with self.assertRaises(Diagnostic) as caught: checked.host_entry('mixed_input')
                self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_standalone_compound_json_is_not_admitted(self):
        checked = load(HERE / 'source.vive')
        for entry in self.packet['entry_layouts']:
            with self.subTest(entry=entry), self.assertRaises(Diagnostic) as caught:
                Emitter(checked).program(entry, [])
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_new_producer_branch_keeps_global_authority_guards(self):
        checked = load(HERE / 'source.vive'); function = checked.functions['produce_result']
        for name, value in [('library', object()), ('externals', {'foreign': object()}),
                            ('resources', {'Lease': object()}), ('host_schemas', {'Row': object()})]:
            with self.subTest(guard=name), patch.object(checked, name, value):
                self.assertFalse(eligible(checked, function))
                with self.assertRaises(Diagnostic) as caught: checked.host_entry('produce_result')
                self.assertEqual(caught.exception.code, 'S_ENTRY')
        with patch.object(checked, 'operation_profile', 'private', create=True):
            self.assertFalse(eligible(checked, function))


if __name__ == '__main__':
    unittest.main()
