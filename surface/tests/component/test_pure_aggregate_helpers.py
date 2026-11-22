"""One pure closure checker supports closed aggregate helper results selectively."""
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
PACKET = ROOT / 'surface/tests/resources/pure-aggregate-helpers'


class PureAggregateHelpers(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_all_selected_aggregate_helper_APIs_and_Core_remain_exact(self):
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

    def test_scalar_parameters_effects_nominals_and_caller_boundary_stay(self):
        original = json.loads((PACKET / 'FENCES.json').read_text())
        corrected = json.loads((PACKET / 'FENCE-ADOPTION.json').read_text())
        self.assertEqual([r['id'] for r in original['rows']], [r['id'] for r in corrected['rows']])
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / 'surface/tests/resources/stack-four/library.vive', directory)
            for old, row in zip(original['rows'], corrected['rows']):
                if row['id'] == 'effectful-transitive-helper':
                    self.assertEqual(old['candidate'], row['candidate'])
                    self.assertEqual(row['control'], (PACKET / 'record-control.vive').read_text())
                else:
                    self.assertEqual(old, row)
                with self.subTest(case=row['id']):
                    path = directory / (row['id'] + '.vive')
                    load(path, library, source=row['control'])
                    if row['id'] == 'record-argument-helper-remains-refused':
                        adoption = json.loads((ROOT / 'surface/tests/resources/copyable-helper-parameters/ADOPTION-PROPOSAL.json').read_text())['rows'][0]
                        self.assertEqual(adoption['exact_original_row'], row)
                        self.assertEqual(adoption['original_expected_code_preserved'], row['expected_code'])
                        checked = load(path, library, source=row['candidate'])
                        for mode in ('inline', 'shared'):
                            core, _ = export(checked, 'run_plain', calls=mode)
                            target = directory / ('adopted-record-parameter-' + mode + '.vive')
                            target.write_text(core)
                            self.core_admits(target)
                        continue
                    if row['id'] == 'aggregate-caller-own-expression-match-stays-refused':
                        adoption = json.loads((ROOT / 'surface/tests/resources/private-match-callers/ADOPTION-PROPOSAL.json').read_text())['rows'][0]
                        self.assertEqual(adoption['exact_original_row'], row)
                        self.assertEqual(adoption['original_expected_code_preserved'], row['expected_code'])
                        checked = load(path, library, source=row['candidate'])
                        for mode in ('inline', 'shared'):
                            core, _ = export(checked, 'run_plain', calls=mode)
                            target = directory / ('adopted-private-caller-' + mode + '.vive')
                            target.write_text(core)
                            self.core_admits(target)
                        continue
                    if row['id'] in {'effectful-transitive-helper'}:
                        load(path, library, source=row['candidate'])
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, library, source=row['candidate'])
                    self.assertEqual(caught.exception.code, row['expected_code'])
                    if row.get('expected_message'):
                        self.assertIn(row['expected_message'], caught.exception.message)

    def test_default_purity_still_refuses_actual_aggregate_helpers(self):
        result = subprocess.run([lake_for(ROOT / 'core', None), '-d', ROOT / 'core',
            'env', 'lean', '--run', PACKET / 'RawDefault.lean', PACKET,
            ROOT / 'surface/tests/resources/stack-four/library.vive'],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('six aggregate refusals and four scalar controls; no checked metadata constructed', result.stdout)


if __name__ == '__main__':
    unittest.main()
