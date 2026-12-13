"""Four admitted mistakes in an imported triple must change its observation."""
import json
from pathlib import Path
import unittest

from surface.tools.json_wire import encode
from surface.tools.native_frontend import request

HERE = Path(__file__).resolve().parents[1] / 'libraries/multi-output'


class StructuredWordMutations(unittest.TestCase):
    def test_the_original_inputs_distinguish_wrong_transfers(self):
        path = HERE / 'triples.vive'
        source = path.read_text()
        packet = json.loads((HERE / 'cases.json').read_text())
        for kind, entry, inputs, old, new, payload in [
            ('swap-second-and-third-fields', 'direct', [8, 1],
             'Digit(b), Digit(c)', 'Digit(c), Digit(b)', [8, 10, 9]),
            ('map-Core-refusal-to-source-Ok', 'direct', [0, 0],
             'return Triple.Err()', 'return Triple.Ok(0, 0, 0)', [0, 0, 0]),
            ('skip-ignored-third-field-guard', 'ignore', [9, 1],
             'Digit(c)', 'Digit(0)', [9]),
            ('reuse-first-call-outputs-on-refusal', 'repeated', [8],
             'return direct(n, 0)?', 'other := direct(n, 0)?\n  return ignored', [8, 9, 10]),
        ]:
            with self.subTest(kind=kind):
                row = next(c for c in packet['cases'] if (c['entry'], c['inputs']) == (entry, inputs))
                report = request('run', path=path, entry=entry, inputs=encode(inputs),
                                 source=source.replace(old, new))['observation']
                self.assertEqual(report, {'status': 'ok', 'result': {'tag': 'Ok', 'payload': payload}})
                tag = 0 if entry == 'ignore' else 1
                self.assertNotEqual([tag, *payload], row.get('words'))


if __name__ == '__main__':
    unittest.main()
