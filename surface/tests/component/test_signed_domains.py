"""Frozen signed contracts; Core/native execution belongs to the independent gate."""
import json
from pathlib import Path
import unittest
from surface.tests.native import Diagnostic, bind_inputs, check, export, load
from surface.tools.json_wire import encode
from surface.tools.native_driver import observe

HERE = Path(__file__).resolve().parents[1] / 'numeric/signed'


class SignedDomains(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = (HERE / 'source.vive').read_text()
        cls.packet = json.loads((HERE / 'CASES.json').read_text())

    def test_frozen_signatures_and_exact_public_endpoints(self):
        checked = check(self.source)
        self.assertEqual(checked.observation['domains']['I'], [str(-(1 << 63)), str((1 << 63) - 1)])
        self.assertEqual(checked.observation['domains']['U'], [0, str((1 << 64) - 1)])
        self.assertEqual(checked.api('identity')['domains'], {'I': ['-9223372036854775808', '9223372036854775807']})
        self.assertEqual(checked.api('unsigned_identity')['domains'], {'U': [0, '18446744073709551615']})
        self.assertEqual(len(self.packet['cases']), 20)

    def test_both_emitters_admit_each_frozen_entry(self):
        checked = check(self.source)
        for entry in dict.fromkeys(r['entry'] for r in self.packet['cases']):
            for shared in (False, True):
                with self.subTest(entry=entry, shared=shared):
                    core, mapping = export(checked, entry, calls='shared' if shared else 'inline')
                    self.assertTrue(mapping)
                    self.assertIn('return ok', core)

    def test_exact_cli_values_encode_without_reinterpreting_unsigned(self):
        checked = check(self.source)
        for case in self.packet['cases']:
            core, _ = bind_inputs(checked, case['entry'], case['semantic_inputs'])
            self.assertIn('proc main', core)
            physical = [int(w) for w in case['expected']['physical_words']]
            text = json.dumps(dict(status='ok', rows=[dict(word=w) for w in physical])) if physical else '{"status":"err"}'
            result_type = checked.functions[case['entry']]['result']
            bounds = checked.observation['domains'].get(result_type)
            self.assertEqual(observe(text, result_type, tuple(map(int, bounds)) if bounds else None),
                             case['expected']['cli']['json'])

    def test_independent_boundary_refusals(self):
        controls = json.loads((HERE / 'NEGATIVES.json').read_text())
        for row in controls['static_refusals']:
            if row['id'] in ('signed-multiplication-deferred', 'signed-division-deferred', 'signed-shift-deferred', 'unused-signed-declaration-with-record-mix'):
                # #413/#415/#417/#418 explicitly adopt Source-only refusals; frozen packet stays unchanged.
                checked = check(row['source'])
                self.assertEqual(checked.api('run')['functions']['run']['result'],
                                 'U' if row['id'] == 'unused-signed-declaration-with-record-mix' else 'S')
                continue
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                check(row['source'])
            self.assertEqual(caught.exception.code, row['expected_code'])
        checked = check(self.source)
        for row in controls['cli_wire_refusals']:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                checked.generate('emit-core', entry=row['entry'], inputs=json.loads(row['input_json_text']))
            self.assertEqual(caught.exception.code, row['expected']['code'])

    def test_informed_negative_byte_store_literals_remain_refused(self):
        import tempfile
        prefix = 'module t; domain Byte=0..255; pub run(edit input:Bytes)->Byte{'
        for statement in ('input[-1]=0;', 'input[0]=-1;'):
            with self.subTest(statement=statement), tempfile.TemporaryDirectory() as directory:
                source = Path(directory) / 'source.vive'
                source.write_text(prefix + statement + 'return 0;}')
                with self.assertRaises(Diagnostic) as caught:
                    load(source, source_profile='readonly-bytes')
                self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_informed_negative_shift_counts_remain_refused(self):
        for source in ('module bad; domain N=0..10; pub run(x:N)->N{return x<<-1;}',
                       'module bad; domain N=0..10; pub run()->N{return 0>>-1;}'):
            with self.subTest(source=source), self.assertRaises(Diagnostic) as caught:
                check(source)
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_unsigned_only_api_and_emission_stay_exact(self):
        # The existing unsigned suite retains its independent expected API.
        directory = HERE.parent / 'full-word'
        packet = json.loads((directory / 'CASES.json').read_text())
        checked = check((directory / 'candidate.vive').read_text())
        self.assertEqual(checked.api('identity'), packet['api_identity_literal'])
        self.assertEqual(encode(-(1 << 63)), '-9223372036854775808')


if __name__ == '__main__':
    unittest.main()
