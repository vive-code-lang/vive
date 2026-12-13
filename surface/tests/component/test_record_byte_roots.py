"""A copied header stays independent when its source bytes change."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.fixtures.byte_records import replay, standalone
from surface.tests.native import Diagnostic, load


class RecordByteRoots(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.path = Path(work.name) / 'client.vive'
        self.text = standalone()
        self.path.write_text(self.text)

    def test_byte_edits_preserve_earlier_records_and_failed_write_prefixes(self):
        replay(self.path, 'byte-roots')

    def test_readonly_bytes_and_nominal_headers_stay_distinct(self):
        for text, reason in (
            (self.text.replace('snapshot(edit input:mutbytes)', 'snapshot(input:bytes)'), 'mutbytes'),
            (self.text + 'record Other first second:u8 derive copy forget\n'
                         'fn bad(other:Other):word => pack(other)?\n', 'expected Header, found Other'),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                load(self.path, source=text)

    def test_unused_declarations_cannot_hide_invalid_fields(self):
        original = load(self.path).api('snapshot')
        current = load(self.path, source=self.text + 'record Ghost value:word\n')
        self.assertEqual(current.api('snapshot'), original)
        for ty, reason in (('Missing', 'unknown record'), ('Ghost', 'cyclic record layout'),
                           ('bytes', 'borrowed byte view')):
            with self.subTest(ty=ty), self.assertRaisesRegex(Diagnostic, reason):
                load(self.path, source=self.text + f'record Ghost value:{ty}\n')


if __name__ == '__main__':
    unittest.main()
