"""The UTF-8 client can select a provider without exporting its private binding."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / 'libraries/utf8'
CLIENT = HERE/'modules/client.vive'
SOURCE = HERE/'source.vive'


class StandardUtf8(unittest.TestCase):
    def test_selected_provider_and_imported_client_share_window_results(self):
        for client in [dict(path=SOURCE, providerFiles=['std.utf8']), dict(path=CLIENT)]:
            for stop, expected in [(4, [0, 3, 0]), (3, [1, 0, 0])]:
                call = request('run', **client, entry='window', inputs=['hex:ffe282acff', 1, stop])
                self.assertEqual(call['observation']['result'], expected)

    def test_repeated_import_keeps_the_step_domain(self):
        source = '''import "modules/client.vive" as u
import "source.vive" (Step)
pub fn width(n:word):u.Step => Step(n)?
'''
        call = request('run', path=HERE/'alias.vive', source=source, entry='width', inputs=[3])
        self.assertEqual(call['observation']['result'], 3)

    def test_binding_needs_a_provider_and_stays_private(self):
        with self.assertRaisesRegex(RuntimeError, 'no public provider'):
            request('check', path=SOURCE)
        with self.assertRaisesRegex(Diagnostic, 'utf8_validate'):
            request('signature', path=CLIENT, entry='utf8_validate')


if __name__ == '__main__':
    unittest.main()
