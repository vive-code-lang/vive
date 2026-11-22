"""Count loops preserve custody of every retained owner."""
from contextlib import contextmanager
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/iteration/function-count-owner-limit'
CORE = ROOT/'core/std/vector_transfer.vive'
PRIOR = ROOT/'surface/tests/collections/retained-forwarders/wrapper'
CHECKS = '''          if bag.count_empty(vec,bag.Count(n))!=bag.Count(n) { broken = true; }
          if bag.count_empty(donor,bag.Count(m))!=bag.Count(m) { broken = true; }
'''


class FunctionCountOwnerLimit(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-function-count-cap-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    @contextmanager
    def tree(self, treatment):
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            for name in ('bag.vive', 'entry.vive'):
                shutil.copy2(PACKET/treatment/name, root/name)
            yield root

    def emit_checked(self, checked, label):
        for mode in ('inline', 'shared'):
            core, mapping = export(checked, 'run', calls=mode)
            self.assertTrue(mapping)
            self.assertIn('call vector_append<word> ', core)
            path = self.directory/(label+'-'+mode+'.vive')
            path.write_text(core)
            self.core_admits(path)

    def test_called_readonly_count_helper_preserves_two_owner_importer_and_Core(self):
        expected = None
        for treatment in ('control', 'candidate'):
            with self.tree(treatment) as root:
                checked = load(root/'entry.vive', self.library)
                if expected is None:
                    expected = checked.api('run')
                else:
                    self.assertEqual(checked.api('run'), expected)
                self.emit_checked(checked, treatment)
        self.assertEqual((PACKET/'control/entry.vive').read_bytes(),
                         (PACKET/'candidate/entry.vive').read_bytes())

    def test_count_helper_must_consume_each_taking_formal(self):
        with self.tree('candidate') as root:
            source = (root/'entry.vive').read_text()
            self.assertEqual(source.count(CHECKS), 1)
            unused = source.replace(CHECKS, '')
            self.assertEqual(unused, (PRIOR/'entry.vive').read_text())
            checked = load(root/'entry.vive', self.library, source=unused)
            self.emit_checked(checked, 'unused-count')
            control = (PACKET/'fences/count-one-owner-control.vive').read_text()
            load(root/'fence.vive', self.library, source=control)
            candidate = (PACKET/'fences/count-two-owner-candidate.vive').read_text()
            load(root/'fence.vive', self.library, source=candidate)

            bag = (root/'bag.vive').read_text()
            anchor = 'pub count_empty(view numbers:Numbers,limit:Count)->Count'
            self.assertEqual(bag.count(anchor), 1)
            (root/'bag.vive').write_text(bag.replace(anchor, anchor.replace('(view ', '(take ')))
            with self.assertRaises(Diagnostic) as caught:
                load(root/'entry.vive', self.library)
            self.assertEqual(caught.exception.code, 'S_RESOURCE')

