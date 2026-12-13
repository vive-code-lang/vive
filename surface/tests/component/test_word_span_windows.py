"""Windows on a checked provider preserve error payloads and evaluation order."""
import unittest

from surface.tests.word_windows import ROOT, cases, replay
from surface.tools.native_frontend import request


class WordSpanWindows(unittest.TestCase):
    def test_relative_bounds_and_ordinary_exits(self):
        rows = cases('windows')
        replay(self, 'windows/ordered.vive', rows['normal'] + rows['whole_root_controls'])

    def test_catching_a_call_does_not_catch_a_bad_window_argument(self):
        path = ROOT / 'windows/ordered.vive'
        # A valid empty child reaches the provider. A reversed child never does.
        for bounds, expected in [([1, 1], {'status': 'ok', 'result': {'tag': 'Err', 'payload': [7]}}),
                                 ([1, 0], {'status': 'err', 'result': None})]:
            with self.subTest(bounds=bounds):
                result = request('run', path=path, entry='ordered', inputs=['span:14', *bounds, 1])
                self.assertEqual(result['observation'], expected)
