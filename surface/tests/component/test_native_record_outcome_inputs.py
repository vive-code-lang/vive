"""Independent compound-input layouts/guards; target execution is separate."""
import json
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.entry_layout import eligible
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

HERE = Path(__file__).resolve().parents[1] / 'records/native-outcome-inputs'


class NativeRecordOutcomeInputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.packet = json.loads((HERE / 'CASES.json').read_text())
        cls.plan = json.loads((HERE / 'PLAN.json').read_text())
        cls.source = (HERE / 'source.vive').read_text()

    def test_manual_parameter_widths_formals_and_input_record_closure(self):
        checked = load(HERE / 'source.vive'); prefix = 'native_compound_inputs.'
        self.assertEqual(len(self.packet['cases']), 12)
        def kind(name):
            return {'Result': [prefix+'Payload', prefix+'Code']} if name.startswith('Result[') else prefix+name
        for entry, row in self.packet['entry_layouts'].items():
            with self.subTest(entry=entry):
                api = checked.api(entry); formals = self.plan['root_formals'][entry]
                self.assertEqual(api['functions'][entry], dict(
                    parameters=[[name, kind(t)] for name, t in row['parameters']],
                    result=kind(row['result_kind']), native_words=dict(carrier='word-leaves-v1',
                        parameters=row['parameter_words'], result_words=row['result_words'],
                        input_formals=formals['inputs'], output_formals=formals['outputs'])))
                self.assertEqual(api['records'], {prefix+'Payload': [
                    ['value', prefix+'Negative'], ['raw', prefix+'U'], ['ready', 'Bool']]})
                self.assertEqual(api['record_words'], {prefix+'Payload':
                    self.packet['relative_record_words']['Payload']})
                wanted = {'Negative', 'U', 'Code'} | ({'S'} if entry == 'combine' else set())
                self.assertEqual(api['domains'], {prefix+k: self.packet['domains'][k] for k in wanted})
                if entry in {'named_echo', 'unused_named', 'combine'}:
                    self.assertEqual(api['sums'], {prefix+'Report': [
                        ['Empty', []], ['Have', [prefix+'Payload']],
                        ['Mixed', [prefix+'Code', prefix+'Payload', 'Bool']]]})
                else:
                    self.assertNotIn('sums', api)
                self.assertTrue(checked.functions[entry].public)
                self.assertFalse(checked.functions[entry].module_only)

    def test_both_emitters_keep_all_manual_root_words_and_source_maps(self):
        checked = load(HERE / 'source.vive')
        for entry, row in self.packet['entry_layouts'].items():
            for shared in (False, True):
                with self.subTest(entry=entry, shared=shared):
                    core, mapping = (emit_shared(checked, entry) if shared else
                                     Emitter(checked).program_export(entry))
                    self.assertTrue(mapping)
                    header = next(line for line in core.splitlines() if line.startswith('proc '))
                    for name in self.plan['root_formals'][entry]['outputs']:
                        self.assertIn(name+'?:word', header)
                    for name in self.plan['root_formals'][entry]['inputs']:
                        self.assertRegex(header, r'\b'+name+r':word\b')
                    self.assertTrue(all(0 < x['core_line'] <= len(core.splitlines()) for x in mapping))

    def test_unused_inputs_still_emit_tag_active_leaf_and_padding_guards(self):
        checked = load(HERE / 'source.vive')
        for entry, bound in [('unused_result', 1), ('unused_named', 2)]:
            for shared in (False, True):
                with self.subTest(entry=entry, shared=shared):
                    core, _ = (emit_shared(checked, entry) if shared else
                               Emitter(checked).program_export(entry))
                    self.assertIn('le v1 '+str(bound)+' else ', core)
                    biased = re.search(r'\bxor (v\d+) v2 9223372036854775808\b', core)
                    self.assertIsNotNone(biased)
                    self.assertIn('le 9223372036854775799 '+biased[1]+' else ', core)
                    self.assertIn('le '+biased[1]+' 9223372036854775806 else ', core)
                    self.assertIn('le v4 1 else ', core)
                    for word in (['v3', 'v4'] if entry == 'unused_result' else
                                 ['v2', 'v3', 'v4', 'v5', 'v6']):
                        self.assertIn('eq '+word+' 0 else ', core)
                    self.assertLess(core.index('le v1 '+str(bound)+' else '), core.rfind('set v0 0'))

    def test_three_static_actors_preserve_nominal_privacy_and_resource_priority(self):
        for row in self.plan['static_controls']:
            text = self.source + row.get('source_recipe', {}).get('append', '')
            with self.subTest(case=row['id']), tempfile.TemporaryDirectory() as directory:
                source = Path(directory) / 'source.vive'; source.write_text(text)
                if row['expected_code_forecast'] in {'S_TYPE', 'S_LIBRARY'}:
                    with self.assertRaises(Diagnostic) as caught: load(source)
                    self.assertEqual(caught.exception.code, row['expected_code_forecast'])
                else:
                    self.assertEqual(row['id'], 'private-compound-helper-still-not-an-entry')
                    checked = load(source)
                    for emit in (lambda: Emitter(checked).program_export(row['entry']),
                                 lambda: emit_shared(checked, row['entry'])):
                        with self.assertRaises(Diagnostic) as caught: emit()
                        self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_compound_native_inputs_do_not_add_standalone_json(self):
        checked = load(HERE / 'source.vive')
        for entry in self.packet['entry_layouts']:
            with self.subTest(entry=entry), self.assertRaises(Diagnostic) as caught:
                Emitter(checked).program(entry, [])
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_input_profile_keeps_the_global_authority_fences(self):
        checked = load(HERE / 'source.vive'); function = checked.functions['unused_result']
        for name, value in [('library', object()), ('externals', {'foreign': object()}),
                            ('resources', {'Lease': object()}), ('host_schemas', {'Row': object()})]:
            with self.subTest(guard=name), patch.object(checked, name, value):
                self.assertFalse(eligible(checked, function))
                with self.assertRaises(Diagnostic) as caught: checked.host_entry('unused_result')
                self.assertEqual(caught.exception.code, 'S_ENTRY')
        with patch.object(checked, 'operation_profile', 'private', create=True):
            self.assertFalse(eligible(checked, function))


if __name__ == '__main__':
    unittest.main()
