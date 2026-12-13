"""Exercise the original byte-store histories with the typed Surface client."""
import json
import os
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.reference_cases import Frame, check_native, load_frame_image
from surface.tests.native import Diagnostic, check, load

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/byte-stores'
SOURCE = HERE / 'typed.vive'


class ByteStores(unittest.TestCase):
    def test_stores_preserve_the_prefix_written_before_a_refusal(self):
        frames = []
        for row in json.loads((HERE / 'CASES.json').read_text())['normal']:
            expected = row['expected']
            frames.append(Frame(row['entry'], (), bytes(row['bytes']), tuple(row['inputs']),
                                expected['ok'], bytes(row['final_bytes']),
                                expected['words'][0] if expected['ok'] else None))
        frames.append(Frame('partial', (), b'AB', (1, 67), True, b'\tC', 9))
        with tempfile.TemporaryDirectory() as temp:
            image = load_frame_image(ROOT / 'core', os.environ.get('CC', 'cc'), Path(temp),
                                     SOURCE, frames, 'vive_store_', ['-O2'])
            check_native(image, 'vive_store_', frames, left=b'L', right=b'R')

    def test_put_keeps_the_same_public_api_without_a_store(self):
        text = SOURCE.read_text()
        start, end = text.index('  input['), text.index('pub fn literal')
        control = load(SOURCE, source=text[:start] + '  return Byte(0)?\n\n' + text[end:])
        self.assertEqual(load(SOURCE).api('put'), control.api('put'))

    def test_readonly_and_scalar_places_cannot_write(self):
        for ty in ('bytes', 'word[]', 'word', 'Bytes'):
            with self.subTest(ty=ty), self.assertRaises(Diagnostic):
                check('domain Bytes = 0..=255\n'
                      f'pub fn change(input:{ty})\n  input[0] = 7\n')

    def test_a_float_is_neither_a_position_nor_a_byte_value(self):
        for stmt in ('input[x] = 7', 'input[0] = x'):
            with self.subTest(stmt=stmt), self.assertRaises(Diagnostic):
                check(f'pub fn change(edit input:mutbytes, x:f32)\n  {stmt}\n')

    def test_oversized_position_literal_cannot_wrap_to_zero(self):
        with self.assertRaises(Diagnostic):
            check('pub fn change(edit input:mutbytes)\n  input[18446744073709551616] = 7\n')


if __name__ == '__main__':
    unittest.main()
