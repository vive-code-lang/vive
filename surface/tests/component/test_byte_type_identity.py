"""A declared value named Bytes keeps its identity with an unused provider."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Provider, load

ROOT = Path(__file__).resolve().parents[3]
CORPUS = ROOT / 'surface/tests/libraries/borrowed-bytes/admission/compatibility.json'
TYPES = {
    "domain-named-Bytes": "domain Bytes = 0..=9",
    "sum-named-Bytes": "pub domain N = 0..=9\npub variant Bytes = Err | Ok n:N derive copy forget",
}


class ByteTypeIdentity(unittest.TestCase):
    def test_unused_provider_preserves_declared_type(self):
        cases = json.loads(CORPUS.read_text())
        entry = cases['entry']
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source, provider = root / 'source.vive', root / 'provider.vive'
            provider.write_text('')
            selected = Provider(provider)
            for row in cases['cases']:
                with self.subTest(case=row['id']):
                    source.write_text(TYPES[row['id']] + f'\npub fn {entry}(value:Bytes):Bytes => value\n')
                    ordinary = load(source)
                    contextual = load(source, library=selected)
                    self.assertEqual(contextual.api(entry), ordinary.api(entry))
                    for program in (ordinary, contextual):
                        emitted = root / 'client.vive'
                        core, _ = program.generate('emit-core-export', entry=entry, outputDir=str(root))
                        emitted.write_text(core)
                        declarations = subprocess.check_output([ROOT / 'core/.lake/build/bin/declarations', emitted])
                        identity, = json.loads(declarations)['procedures']
                        value, result = (arg['ty'] for arg in identity['formals'])
                        self.assertEqual(value, result)
                        if row['kind'] == 'nominal-numeric-domain':
                            self.assertEqual((value['kind'], value['bounds']), ('domain', [0, 9]))
                        else:
                            self.assertEqual(value['kind'], 'nominal')


if __name__ == '__main__':
    unittest.main()
