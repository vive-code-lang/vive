"""Shared imports preserve nominal domains and recheck changes to the leaf."""
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.word_windows import ROOT, cases, replay
from surface.tools.native_frontend import Diagnostic, request


class WordModuleDAG(unittest.TestCase):
    def test_shared_leaf_and_nested_windows(self):
        replay(self, 'module-dag/imports/client.vive', cases('module-dag')['normal'])

    def test_both_importers_observe_leaf_edits_and_public_visibility(self):
        with tempfile.TemporaryDirectory() as tmp:
            files = shutil.copytree(ROOT / 'module-dag/imports', Path(tmp) / 'graph')
            call = dict(path=files / 'client.vive', entry='total', inputs=['span:2,3,5', 1, 3])
            self.assertEqual(request('run', **call)['observation']['result'], 8)
            leaf = files / 'cell.vive'
            original = leaf.read_text()
            leaf.write_text(original.replace('Value(xs[i])', 'Value(xs[i] + 1)'))
            self.assertEqual(request('run', **call)['observation']['result'], 10)
            leaf.write_text(original.replace('pub fn pick', 'fn pick'))
            with self.assertRaisesRegex(Diagnostic, "does not export 'pick'"):
                request('run', **call)
            leaf.write_text(original)
            types = files / 'types.vive'
            types.write_text(types.read_text().replace('pub domain Index', 'domain Index'))
            with self.assertRaisesRegex(Diagnostic, "does not export 'Index'"):
                request('run', **call)
