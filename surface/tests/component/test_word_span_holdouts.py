"""Client names cannot supply permissions missing from a lexical binding."""
from pathlib import Path
import tempfile
import unittest

from surface.tools.native_frontend import Diagnostic, request


class WordSpanHoldouts(unittest.TestCase):
    def test_reexport_keeps_the_actual_target_signature(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / 'source.vive'
            path.write_text('pub import reader (keep as run)\n')
            reader = root / 'reader.vive'
            reader.write_text('pub fn keep(xs:span):bool => true\n')
            args = dict(path=path, entry='run', inputs=['span:2'])
            self.assertIs(request('run', **args)['observation']['result'], True)
            reader.write_text('pub fn keep(xs:word):bool => true\n')
            with self.assertRaises(Diagnostic) as error:
                request('run', **args)
            self.assertEqual(error.exception.code, 'S_INPUT')

    def test_lexical_scalar_shadow_cannot_be_used_as_a_span(self):
        source = '''fn inside(xs:span):word => xs[0]
pub fn read(xs:span, pick:bool):word
  if pick
    xs:word := 1
    return inside(xs)?
  return 0
'''
        with self.assertRaisesRegex(Diagnostic, 'expected span'):
            request('check', path='<source>', source=source)
