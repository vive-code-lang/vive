"""Closed helper parameters require value modes and independent scalar defaults."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from benchmarks.build import lake_for
from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/resources/copyable-helper-parameters'


class CopyableHelperParameters(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_value_parameter_actors_preserve_exact_APIs_and_Core(self):
        apis = json.loads((PACKET / 'API-SELECTION.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / 'surface/tests/resources/stack-four/library.vive', directory)
            for shape in ('record', 'named'):
                for treatment in ('control', 'candidate'):
                    checked = load(PACKET / f'{shape}-{treatment}.vive', library)
                    for entry, literal in apis[shape].items():
                        expected = dict(literal, fingerprint=hashlib.sha256(json.dumps(
                            literal, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
                        with self.subTest(shape=shape, treatment=treatment, entry=entry):
                            self.assertEqual(checked.api(entry), expected)
                            for mode in ('inline', 'shared'):
                                core, mapping = export(checked, entry, calls=mode)
                                self.assertTrue(mapping)
                                target = directory / f'{shape}-{treatment}-{entry}-{mode}.vive'
                                target.write_text(core)
                                self.core_admits(target)

    def test_actual_modes_and_caller_contracts_remain_checked(self):
        fences = json.loads((PACKET / 'FENCES.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / 'surface/tests/resources/stack-four/library.vive', directory)
            for row in fences['rows']:
                with self.subTest(case=row['id']):
                    path = directory / (row['id'] + '.vive')
                    load(path, library, source=row['control'])
                    if row['id'] == 'aggregate-parameter-own-expression-match-caller-stays-refused':
                        adoption = json.loads((ROOT / 'surface/tests/resources/private-match-callers/ADOPTION-PROPOSAL.json').read_text())['rows'][1]
                        self.assertEqual(adoption['exact_original_row'], row)
                        self.assertEqual(adoption['original_expected_code_preserved'], row['expected_code'])
                        checked = load(path, library, source=row['candidate'])
                        for mode in ('inline', 'shared'):
                            core, _ = export(checked, 'run_plain', calls=mode)
                            target = directory / ('adopted-private-caller-' + mode + '.vive')
                            target.write_text(core)
                            self.core_admits(target)
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, library, source=row['candidate'])
                    self.assertEqual(caught.exception.code, row['expected_code'])
                    if row.get('expected_message'):
                        self.assertIn(row['expected_message'], caught.exception.message)

    def test_actual_default_parameters_and_transitive_modes_stay_isolated(self):
        result = subprocess.run([lake_for(ROOT / 'core', None), '-d', ROOT / 'core',
            'env', 'lean', '--run', PACKET / 'RawDefault.lean', PACKET,
            ROOT / 'surface/tests/resources/stack-four/library.vive'],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('eight refusals, four scalar positives, one genuine record mode refusal', result.stdout)


if __name__ == '__main__':
    unittest.main()
