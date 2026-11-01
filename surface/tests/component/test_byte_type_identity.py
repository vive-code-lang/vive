"""A future byte profile must preserve declared value types named Bytes."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Emitter
from surface.compiler.modules import load

ROOT = Path(__file__).resolve().parents[3]
CORPUS = ROOT / 'surface/tests/libraries/borrowed-bytes/admission/compatibility.json'


class ByteTypeIdentity(unittest.TestCase):
    def compare(self, name):
        corpus = json.loads(CORPUS.read_text())
        case = next(c for c in corpus['cases'] if c['id'] == name)
        with tempfile.TemporaryDirectory() as directory:
            place = Path(directory)
            source, provider = place / 'source.vive', place / 'provider.vive'
            source.write_text(case['source'])
            provider.write_text('import storage\n')
            # An unused, empty projection supplies profile context only. This
            # component test makes no Core query/admission or execution claim.
            selected = CoreLibrary.for_source(provider, {'procedures': [], 'nominals': []}, place)
            ordinary = load(source)
            contextual = load(source, library=selected)
            expected = ordinary.api(corpus['entry'])
            self.assertEqual(expected['profile'], corpus['api_profile'])
            self.assertEqual(contextual.api(corpus['entry']), expected)
            self.assertNotIn('access', expected['functions'][corpus['entry']])
            for checked in (ordinary, contextual):
                core, mappings = Emitter(checked).program_export(corpus['entry'])
                self.assertTrue(mappings)
                self.assertNotIn(':bytes', core)
                self.assertIn(':word', core)

    def test_numeric_domain_name_keeps_value_identity_with_unused_provider(self):
        self.compare('domain-named-Bytes')

    def test_copyable_sum_name_keeps_value_identity_with_unused_provider(self):
        self.compare('sum-named-Bytes')


if __name__ == '__main__':
    unittest.main()
