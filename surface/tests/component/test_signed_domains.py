"""Frozen signed contracts; Core/native execution belongs to the independent gate."""
import json
from pathlib import Path
import unittest
from surface.compiler.frontend import Checked, Diagnostic, Emitter, compile_source
from surface.compiler.json_wire import decode_inputs, encode
from surface.compiler.model import Token
from surface.compiler.native_driver import observe
from surface.compiler.shared import emit_shared

HERE = Path(__file__).resolve().parents[1] / 'numeric/signed'


class SignedDomains(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = (HERE / 'source.vive').read_text()
        cls.packet = json.loads((HERE / 'CASES.json').read_text())

    def test_frozen_signatures_and_exact_public_endpoints(self):
        checked = Checked(self.source)
        self.assertEqual(checked.domains['I'], (-(1 << 63), (1 << 63) - 1))
        self.assertEqual(checked.domains['U'], (0, (1 << 64) - 1))
        self.assertEqual(checked.api('identity')['domains'], {'I': ['-9223372036854775808', '9223372036854775807']})
        self.assertEqual(checked.api('unsigned_identity')['domains'], {'U': [0, '18446744073709551615']})
        self.assertEqual(len(self.packet['cases']), 20)

    def test_both_emitters_admit_each_frozen_entry(self):
        checked = Checked(self.source)
        for entry in dict.fromkeys(r['entry'] for r in self.packet['cases']):
            for shared in (False, True):
                with self.subTest(entry=entry, shared=shared):
                    core, mapping = emit_shared(checked, entry) if shared else Emitter(checked).program_export(entry)
                    self.assertTrue(mapping)
                    self.assertIn('return ok', core)

    def test_exact_cli_values_encode_without_reinterpreting_unsigned(self):
        checked = Checked(self.source)
        for case in self.packet['cases']:
            token = checked.functions[case['entry']].token
            inputs = decode_inputs(case['semantic_inputs'], token)
            core, _ = Emitter(checked).program(case['entry'], inputs)
            self.assertIn('proc main', core)
            physical = [int(w) for w in case['expected']['physical_words']]
            text = json.dumps(dict(status='ok', rows=[dict(word=w) for w in physical])) if physical else '{"status":"err"}'
            result_type = checked.functions[case['entry']].result
            self.assertEqual(observe(text, result_type, checked.domains.get(result_type)), case['expected']['cli']['json'])

    def test_independent_boundary_refusals(self):
        controls = json.loads((HERE / 'NEGATIVES.json').read_text())
        for row in controls['static_refusals']:
            if row['id'] in ('signed-multiplication-deferred', 'signed-division-deferred', 'signed-shift-deferred', 'unused-signed-declaration-with-record-mix'):
                # #413/#415/#417/#418 explicitly adopt Source-only refusals; frozen packet stays unchanged.
                checked = Checked(row['source'])
                self.assertEqual(checked.api('run')['functions']['run']['result'],
                                 'U' if row['id'] == 'unused-signed-declaration-with-record-mix' else 'S')
                continue
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                Checked(row['source'])
            self.assertEqual(caught.exception.code, row['expected_code'])
        checked = Checked(self.source)
        for row in controls['cli_wire_refusals']:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                values = decode_inputs(json.loads(row['input_json_text']), Token('', 1, 1))
                Emitter(checked).program(row['entry'], values)
            self.assertEqual(caught.exception.code, row['expected']['code'])

    def test_informed_negative_byte_store_literals_remain_refused(self):
        import tempfile
        from surface.compiler.modules import load
        from surface.compiler.profiles import SourceProfile
        prefix = 'module t; domain Byte=0..255; pub run(edit input:Bytes)->Byte{'
        for statement in ('input[-1]=0;', 'input[0]=-1;'):
            with self.subTest(statement=statement), tempfile.TemporaryDirectory() as directory:
                source = Path(directory) / 'source.vive'
                source.write_text(prefix + statement + 'return 0;}')
                with self.assertRaises(Diagnostic) as caught:
                    load(source, source_profile=SourceProfile.READONLY_BYTES)
                self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_informed_negative_shift_counts_remain_refused(self):
        for source in ('module bad; domain N=0..10; pub run(x:N)->N{return x<<-1;}',
                       'module bad; domain N=0..10; pub run()->N{return 0>>-1;}'):
            with self.subTest(source=source), self.assertRaises(Diagnostic) as caught:
                Checked(source)
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_unsigned_only_api_and_emission_stay_exact(self):
        # The existing unsigned suite retains its independent expected API.
        directory = HERE.parent / 'full-word'
        packet = json.loads((directory / 'CASES.json').read_text())
        checked = Checked((directory / 'candidate.vive').read_text())
        self.assertEqual(checked.api('identity'), packet['api_identity_literal'])
        self.assertEqual(encode(-(1 << 63)), '-9223372036854775808')


if __name__ == '__main__':
    unittest.main()
