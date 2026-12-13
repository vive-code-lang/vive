"""Lexical visibility and authored declaration positions in a checked reader."""
import unittest

from surface.tests.component.custody_support import CLIENT
from surface.tools.native_frontend import Diagnostic, request


class AuthoredSites(unittest.TestCase):
    def test_initializer_sees_the_owner_and_the_loop_counter_stays_local(self):
        source = CLIENT.read_text()
        request('check', path=CLIENT, source=source.replace('total = Total(h)', 'total = Total(i)'))
        for before, after, message in [
            ('h:Code := 0', 'h:Code := Code(h)', 'expected an integer, found Reader'),
            ('for i in 0..word(limit)', 'for i in 0..i', "unknown place 'i'"),
            ('Ok(_) => return Ok(total)', 'Ok(_) => return Ok(Total(i))', "unknown place 'i'"),
        ]:
            with self.subTest(after=after), self.assertRaisesRegex(Diagnostic, message):
                request('check', path=CLIENT, source=source.replace(before, after, 1))

    def test_unicode_and_crlf_shift_unsaved_declarations_by_one_line(self):
        overlay = '# café 🌿\r\n' + CLIENT.read_text().replace('\n', '\r\n')
        for entry in ('run', 'idle', 'relay'):
            with self.subTest(entry=entry):
                original, = request('signature', path=CLIENT, entry=entry)['signatures']
                moved, = request('signature', path=CLIENT, entry=entry, source=overlay)['signatures']
                location = original['declaration']
                self.assertEqual(moved['declaration'], dict(location, line=location['line'] + 1))
                self.assertEqual(moved['frame'], original['frame'])


if __name__ == '__main__':
    unittest.main()
