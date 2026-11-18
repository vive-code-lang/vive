"""Record-bearing library results compose with checked resource-site matches."""
import hashlib
import json
from pathlib import Path
import tempfile
import subprocess
import unittest

from benchmarks.build import lake_for
from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/resources/record-payload-consumers'


class RecordPayloadConsumers(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_library_consumer_actors_preserve_exact_APIs_and_Core(self):
        apis = json.loads((PACKET / 'API-SELECTION.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / 'surface/tests/resources/stack-four/library.vive', directory)
            for shape in ('result', 'named'):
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

    def test_owning_nominal_effect_and_context_boundaries_remain_checked(self):
        fences = json.loads((PACKET / 'FENCES.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / 'surface/tests/resources/stack-four/library.vive', directory)
            libraries = {'surface/tests/resources/stack-four/library.vive': library}
            for row in fences['rows']:
                if row['provider'] not in libraries:
                    libraries[row['provider']] = self.provider(ROOT / row['provider'], directory)
                library = libraries[row['provider']]
                with self.subTest(case=row['id']):
                    path = directory / (row['id'] + '.vive')
                    load(path, library, source=row['control'])
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, library, source=row['candidate'])
                    self.assertEqual(caught.exception.code, row['expected_code'])
                    if row.get('expected_message'):
                        self.assertIn(row['expected_message'], caught.exception.message)

    def test_mapping_only_contexts_do_not_grant_record_payload_permission(self):
        result = subprocess.run([lake_for(ROOT / 'core', None), '-d', ROOT / 'core',
            'env', 'lean', '--run', PACKET / 'RawMapping.lean', PACKET],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('owner/carrier mapping-only payload contexts remain denied', result.stdout)



if __name__ == '__main__':
    unittest.main()
