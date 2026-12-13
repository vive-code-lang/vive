"""A checked import preserves scalar width and nested slice element types."""
from pathlib import Path
import unittest

from surface.tools.native_frontend import Diagnostic, request

CLIENT = Path(__file__).resolve().parents[1] / 'libraries/octet-projection/bytes.vive'


class OctetProjection(unittest.TestCase):
    def test_typed_slice_and_octet_are_passed_in_order(self):
        row = request('run', path=CLIENT, entry='check', inputs=[255, [3, 4]])
        self.assertEqual(row['observation'], {'status': 'ok', 'result': 257})

    def test_neither_scalar_nor_slice_can_widen_to_word(self):
        for argument, expected in [('value', 'u8'), ('input', 'slice<u8>')]:
            source = CLIENT.read_text().replace(argument + ':u8', argument + ':word')
            with self.subTest(argument=argument), self.assertRaisesRegex(Diagnostic, 'expected ' + expected):
                request('check', path=CLIENT, source=source)
