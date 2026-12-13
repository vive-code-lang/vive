"""Nominal integer comparisons have lexical operands and preserve their type."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, request

CLIENT = Path(__file__).resolve().parents[1] / 'stdlib/order/client.vive'


class StandardOrder(unittest.TestCase):
    def test_unselected_import_cannot_change_min(self):
        source = 'import "other.vive"\npub fn compare(a b:word):word => min(a,b)*10 + other.min(a,b)?\n'
        other = 'pub fn min(a b:word):word => a\n'
        call = request('run', path=CLIENT, source=source, files={'other.vive': other},
                       entry='compare', inputs=[8, 5])
        self.assertEqual(call['observation']['result'], 58)

    def test_same_bounds_do_not_merge_private_nominals(self):
        source = CLIENT.read_text() + 'fn bad(a:Count, b:Secret):Count => min(a,b)\n'
        with self.assertRaisesRegex(Diagnostic, 'Secret'):
            request('check', path=CLIENT, source=source)


if __name__ == '__main__':
    unittest.main()
