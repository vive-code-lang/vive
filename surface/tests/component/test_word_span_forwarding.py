"""Forwarders retain public argument order, bound values and visibility."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.word_windows import cases, replay
from surface.tools.native_frontend import Diagnostic, request


class WordSpanForwarding(unittest.TestCase):
    def test_whole_span_argument_position_and_bound_index(self):
        rows = cases('forwarding')
        replay(self, 'forwarding/forward.vive', rows['normal'])
        replay(self, 'helpers/unlinked.vive', [dict(rows['controls'][0], entry='disabled')])

    def test_alias_retargeting_reloads_the_provider(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'lib.vive').write_text('pub fn left(xs:span):word => xs[0]\n'
                                           'pub fn right(xs:span):word => xs[1]\n'
                                           'fn hidden(xs:span):word => xs.len\n')
            path = root / 'client.vive'
            args = dict(path=path, entry='read', inputs=['span:5,8'])
            for target, value in [('left', 5), ('right', 8)]:
                path.write_text(f'pub import lib ({target} as read)\n')
                self.assertEqual(request('run', **args)['observation']['result'], value)
            path.write_text('pub import lib (hidden as read)\n')
            with self.assertRaisesRegex(Diagnostic, "does not export 'hidden'"):
                request('run', **args)
