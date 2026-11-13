"""Later independent view-access and lexical-root refusal controls."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic
from surface.compiler.modules import load

HERE = Path(__file__).resolve().parents[1]/'libraries/word-spans'


class WordSpanHoldouts(unittest.TestCase):
    def test_static_forwarding_retains_exact_defined_view_access(self):
        case = next(c for c in json.loads((HERE/'holdouts.json').read_text())['cases']
                    if c['id']=='static-import-forwarding-does-not-invent-view-access')
        self.assertEqual(case['expected'], {'status': 'rejected', 'code': 'S_VIEW'})
        # The frozen old refusal is explicitly superseded by S-MODULE-008.
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name, text in case['files'].items():
                path = root/name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            checked = load(root/'source.vive')
            self.assertEqual(checked.api('run')['functions']['run']['access'], {'words': 'view'})
            provider = root/'lib/reader.vive'
            provider.write_text(provider.read_text().replace('view words', 'words'))
            with self.assertRaises(Diagnostic) as caught:
                load(root/'source.vive')
            self.assertEqual(caught.exception.code, 'S_VIEW')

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
