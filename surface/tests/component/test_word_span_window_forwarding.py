"""Call re-exported helpers and a client with bound window coordinates."""
import unittest

from surface.tests.word_windows import cases, replay


class WordWindowAliases(unittest.TestCase):
    def test_reexported_windows_and_bound_read(self):
        rows = cases('window-forwarding')
        replay(self, 'window-forwarding/forward.vive', rows['normal'] + rows['controls'])
