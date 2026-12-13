"""Checked importers preserve borrowed arguments and the defining module's types."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.word_windows import cases, replay
from surface.tools.native_frontend import Diagnostic, request


class WordSpanModules(unittest.TestCase):
    def test_imported_calls_and_nested_windows(self):
        rows = cases('modules')
        replay(self, 'modules/client.vive', rows['normal'] + rows['controls'])

    def test_same_spelling_in_a_client_does_not_change_the_imported_domain(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'lib.vive').write_text('pub domain Words = 0..=9\n'
                                           'pub fn first(xs:span):Words => Words(xs[0])\n')
            source = '''import lib
pub domain Words = 0..=99
pub fn run(xs:span):Words => Words(lib.first(xs)?)
'''
            args = dict(path=root / 'client.vive', source=source, entry='run')
            for n, value in [(9, 9), (10, None)]:
                report = request('run', **args, inputs=['span:' + str(n)])
                self.assertEqual(report['observation'], {'status': 'ok' if value is not None else 'err', 'result': value})
            with self.assertRaisesRegex(Diagnostic, 'expected span'):
                request('check', path=args['path'], source=source.replace('xs:span', 'xs:Words'))
