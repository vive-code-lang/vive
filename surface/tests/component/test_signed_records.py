"""Independent record leaf layouts; actual native behavior has its own receiver."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
from surface.tests.component.test_native_records import leaves

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/numeric/signed/records'


class SignedRecords(unittest.TestCase):
    def test_independent_leaf_order_and_every_emitter(self):
        packet = json.loads((HERE / 'CASES.json').read_text())
        self.assertEqual(len(packet['cases']), 12)
        checked = load(HERE / 'source.vive')
        for entry, expected in packet['entry_layouts'].items():
            with self.subTest(entry=entry):
                api = checked.api(entry)
                function = api['functions'][entry]
                actual = []
                for name, kind in function['parameters']:
                    actual.extend(path for path, _, _ in leaves(api, kind, (name,)))
                self.assertEqual(actual, expected['input_paths'])
                self.assertEqual([p for p, _, _ in leaves(api, function['result'])],
                                 expected['result_paths'])
                self.assertEqual(function['native_words']['result_words'],
                                 len(expected['result_paths']))
                for shared in (False, True):
                    core, mapping = emit_shared(checked, entry) if shared else Emitter(checked).program_export(entry)
                    self.assertTrue(mapping)
                    self.assertIn('return err', core)

    def test_exact_domains_do_not_reinterpret_unsigned_siblings(self):
        checked = load(HERE / 'source.vive')
        api = checked.api('raw')
        self.assertEqual(api['domains'], {
            'signed_records.I': ['-9223372036854775808', '9223372036854775807'],
            'signed_records.U': [0, '18446744073709551615']})
        self.assertEqual(api['record_words']['signed_records.Raw'],
                         [['unsigned', 0, 1], ['signed', 1, 1]])

    def test_four_frozen_profile_and_nominal_refusals(self):
        rows = json.loads((HERE / 'NEGATIVES.json').read_text())['cases']
        for row in rows:
            if row['id'] == 'signed-sum-still-excluded':
                # #419 explicitly adopts this Source-only admission; frozen bytes remain.
                from surface.compiler.frontend import Checked
                Checked(row['source'])
                continue
            with self.subTest(case=row['id']), tempfile.TemporaryDirectory() as temporary:
                directory = Path(temporary)
                library = None
                if 'source_recipe' in row:
                    recipe = row['source_recipe']
                    text = (ROOT / recipe['base_path']).read_text()
                    old, new = recipe['replace_once']
                    self.assertEqual(text.count(old), 1)
                    text = text.replace(old, new)
                    interface = json.loads((ROOT / 'surface/tests/host-fields/provider-interface.json').read_text())
                    library = CoreLibrary.for_source(ROOT / recipe['core_library'], interface, directory)
                else:
                    text = row['source']
                source = directory / 'source.vive'
                source.write_text(text)
                with self.assertRaises(Diagnostic) as caught:
                    load(source, library, source_profile=SourceProfile.READONLY_BYTES)
                self.assertEqual(caught.exception.code,
                                 'S_LIBRARY' if row['id'] == 'signed-resource-still-excluded' else row['expected_code'])

    def test_informed_private_record_parameter_inference(self):
        text = (HERE / 'source.vive').read_text().replace(
            'step(value:Mixed,amount:S)', 'step(value,amount)')
        checked = load(HERE / 'source.vive', source=text)
        self.assertEqual([str(p.root().name) for p in checked.functions['step'].parameter_types],
                         ['signed_records.Mixed', 'signed_records.S'])
        for entry in ('helper', 'nested'):
            Emitter(checked).program_export(entry)
            emit_shared(checked, entry)

    def test_standalone_record_json_stays_excluded(self):
        checked = load(HERE / 'source.vive')
        with self.assertRaises(Diagnostic) as caught:
            Emitter(checked).program('raw', [])
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')


if __name__ == '__main__':
    unittest.main()
