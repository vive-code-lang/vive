"""Independent compound-input layouts/guards; target execution is separate."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import bind_inputs, Diagnostic, export, load, Provider, request

HERE = Path(__file__).resolve().parents[1] / 'records/native-outcome-inputs'


class NativeRecordOutcomeInputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.packet = json.loads((HERE / 'CASES.json').read_text())
        cls.plan = json.loads((HERE / 'PLAN.json').read_text())
        cls.source = (HERE / 'source.vive').read_text()

    def test_typed_call_binds_named_fields_and_only_the_active_payload(self):
        def run(entry, *args):
            return request('run', path=str(HERE / 'source.vive'), entry=entry,
                           inputs=list(args))['observation']

        raw = '18446744073709551615'
        extra = dict(ready=False, raw=raw, value=-3)
        item = dict(value=-7, ready=True, raw=21)
        ok = dict(tag='Ok', payload=[item])
        mixed = dict(tag='Mixed', payload=[1, dict(value=-5, raw=raw, ready=True), False])
        self.assertEqual(run('combine', ok, 2, extra), dict(status='ok', value=mixed))
        err = dict(tag='Err', payload=[0])
        self.assertEqual(run('result_echo', err), dict(status='ok', value=err))
        with self.assertRaisesRegex(Diagnostic, r'\.ready'):
            run('result_echo', dict(tag='Ok', payload=[dict(item, ready=1)]))
        item['value'] = -1
        self.assertEqual(run('unused_result', ok), dict(status='trap'))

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
                self.assertIn(entry, checked.api()['functions'])

    def test_both_emitters_keep_all_manual_root_words_and_source_maps(self):
        checked = load(HERE / 'source.vive')
        for entry, row in self.packet['entry_layouts'].items():
            for calls in ('inline', 'shared'):
                with self.subTest(entry=entry, calls=calls):
                    core, mapping = export(checked, entry, calls=calls)
                    self.assertTrue(mapping)
                    header = next(line for line in core.splitlines() if line.startswith('proc '))
                    for name in self.plan['root_formals'][entry]['outputs']:
                        self.assertIn(name+'?:word', header)
                    for name in self.plan['root_formals'][entry]['inputs']:
                        self.assertRegex(header, r'\b'+name+r':word\b')
                    self.assertTrue(all(0 < x['core_line'] <= len(core.splitlines()) for x in mapping))

    def test_unused_inputs_check_active_leaves_tags_and_padding_before_return(self):
        checked = load(HERE / 'source.vive')
        # These entries return a single Code word, so Core's public word-entry
        # interpreter can observe the raw inputs, including malformed tags.
        native = HERE.parents[3] / 'core/.lake/build/bin/nativeC'
        for entry in ('unused_result', 'unused_named'):
            histories = [(case['id'], case['physical_inputs'], case['expected']['status'])
                         for case in self.packet['cases'] if case['entry'] == entry]
            width = self.packet['entry_layouts'][entry]['input_words']
            valid = [1, 0, 0, 0] if entry == 'unused_result' else [0] * width
            histories.append(('valid-input', valid, 'ok'))
            for calls in ('inline', 'shared'):
                core, _ = export(checked, entry, calls=calls)
                with tempfile.TemporaryDirectory() as directory:
                    path = Path(directory) / 'unit.vive'
                    path.write_text(core)
                    for case, words, status in histories:
                        with self.subTest(entry=entry, calls=calls, case=case):
                            run = subprocess.run([native, 'reference', path, 'surface_export',
                                                  *map(str, words)], capture_output=True, text=True)
                            self.assertEqual(run.returncode, 0, run.stderr)
                            expected = {'status': 'err', 'result': None} if status == 'trap' else {'status': 'ok', 'result': 0}
                            self.assertEqual(json.loads(run.stdout), expected)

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
                    for emit in (lambda: export(checked, row['entry']),
                                 lambda: export(checked, row['entry'], calls='shared')):
                        with self.assertRaises(Diagnostic) as caught: emit()
                        self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_compound_native_inputs_do_not_add_standalone_json(self):
        checked = load(HERE / 'source.vive')
        for entry in self.packet['entry_layouts']:
            with self.subTest(entry=entry), self.assertRaises(Diagnostic) as caught:
                bind_inputs(checked, entry, [])
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_unrelated_views_and_providers_preserve_entry_layout(self):
        # Unsigned values isolate entry eligibility from the signed-domain profile.
        source = ('module authority; pub domain N=0..3; pub record Payload{value:N;}'
                  'pub consume(value:Result[Payload,N])->N{return 0;}')
        provider = Provider(HERE / 'unused-provider.vive', dict(nominals=[], procedures=[]))
        path = HERE / 'source.vive'
        for checked in (load(path, provider, source=source),
                        load(path, source=source + 'pub count(view data:Bytes)->N{return N(data.len);}')):
            self.assertIn('native_words', checked.api('consume')['functions']['consume'])
            for calls in ('inline', 'shared'):
                export(checked, 'consume', calls=calls)


if __name__ == '__main__':
    unittest.main()
