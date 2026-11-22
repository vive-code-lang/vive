"""Private match callers retain exact visibility, purity and transport contracts."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/resources/private-match-callers'


class PrivateMatchCallers(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_private_caller_actors_preserve_exact_APIs_and_Core(self):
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

    def test_public_result_and_whole_body_purity_boundaries_remain_checked(self):
        fences = json.loads((PACKET / 'FENCES.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = self.provider(ROOT / 'surface/tests/resources/stack-four/library.vive', directory)
            for row in fences['rows']:
                with self.subTest(case=row['id']):
                    path = directory / (row['id'] + '.vive')
                    load(path, library, source=row['control'])
                    if row['id'] in {
                        'named-public-caller-stays-refused', 'record-public-caller-stays-refused',
                        'record-payload-result-caller-remains-outside', 'unused-private-caller-self-purity',
                    }:
                        load(path, library, source=row['candidate'])
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, library, source=row['candidate'])
                    self.assertEqual(caught.exception.code, row['expected_code'])
                    if row.get('expected_message'):
                        self.assertIn(row['expected_message'], caught.exception.message)



if __name__ == '__main__':
    unittest.main()
