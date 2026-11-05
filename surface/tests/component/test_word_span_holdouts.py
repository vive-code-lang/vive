"""Later independent view-access and lexical-root refusal controls."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic
from surface.compiler.modules import load

HERE = Path(__file__).resolve().parents[1]/'libraries/word-spans'


class WordSpanHoldouts(unittest.TestCase):
    def test_static_forwarding_cannot_infer_view_access(self):
        self.check('static-import-forwarding-does-not-invent-view-access')

    def test_lexical_scalar_shadow_cannot_be_used_as_root(self):
        self.check('block-local-scalar-cannot-substitute-for-root')

    def check(self, id):
        case = next(c for c in json.loads((HERE/'holdouts.json').read_text())['cases'] if c['id']==id)
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name, text in case['files'].items():
                path = root/name; path.parent.mkdir(parents=True,exist_ok=True); path.write_text(text)
            with self.assertRaises(Diagnostic) as caught:
                load(root/'source.vive')
            self.assertEqual(caught.exception.code, case['expected']['code'])


if __name__ == '__main__':
    unittest.main()
