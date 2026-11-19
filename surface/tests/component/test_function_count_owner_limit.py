"""Count-specific owner limits do not restrict unrelated ordinary functions."""
from contextlib import contextmanager
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from benchmarks.build import lake_for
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

    def test_unused_count_helper_and_actual_count_function_owner_cap(self):
        with self.tree('candidate') as root:
            source = (root/'entry.vive').read_text()
            self.assertEqual(source.count(CHECKS), 1)
            unused = source.replace(CHECKS, '')
            self.assertEqual(unused, (PRIOR/'entry.vive').read_text())
            checked = load(root/'entry.vive', self.library, source=unused)
            self.emit_checked(checked, 'unused-count')
            control = (PACKET/'fences/count-one-owner-control.vive').read_text()
            load(root/'fence.vive', self.library, source=control)
            refused = (PACKET/'fences/count-two-owner-candidate.vive').read_text()
            with self.assertRaises(Diagnostic) as caught:
                load(root/'fence.vive', self.library, source=refused)
            self.assertEqual(caught.exception.code, 'S_RESOURCE')
            self.assertIn('at most 1 simultaneous Source owners are admitted', caught.exception.message)
            # The graph-level retained-helper classifier remains authoritative.
            bag = (root/'bag.vive').read_text()
            anchor = 'pub count_empty(view numbers:Numbers,limit:Count)->Count'
            self.assertEqual(bag.count(anchor), 1)
            (root/'bag.vive').write_text(bag.replace(anchor, anchor.replace('(view ', '(take ')))
            with self.assertRaises(Diagnostic) as caught:
                load(root/'entry.vive', self.library)
            self.assertEqual(caught.exception.code, 'S_RESOURCE')
            self.assertIn('count loops require an ordinary retained edit or view helper', caught.exception.message)

    def test_explicit_raw_one_owner_limit_is_not_a_per_function_waiver(self):
        result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
            'env', 'lean', '--run', PACKET/'RawCaps.lean', PACKET, CORE],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0,
                         f'actual raw-cap fixture exit {result.returncode}\n{result.stdout}{result.stderr}')
        self.assertIn('PASS genuine Frontend graphs retain explicit raw Pipeline owner limit one', result.stdout)
        self.assertIn('PASS genuine counted body applies minimum of global one and count four', result.stdout)
