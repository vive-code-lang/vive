"""Permissions, nominal identity and custody at an imported collection call."""
import subprocess
import unittest

from surface.tests.fixtures.core import BIN
from surface.tests.fixtures.counted_collection import BAG, POLICY, replay, stage
from surface.tests.fixtures.packages import workspace
from surface.tools.native_frontend import Diagnostic, request


class CountModuleAuthority(unittest.TestCase):
    def test_owner_cannot_be_unpacked_consumed_or_exchanged(self):
        with workspace() as work:
            entry = stage(work, 'imported')
            (work / 'other.vive').write_text(BAG.replace('module bag', 'module other'))
            source = ('import "other.vive" as other\n' + POLICY).split('  for i in ..limit')[0]
            for body, error in [
                ('let store:buffer<word>\n    unpack numbers store', 'private to its module'),
                ('invoke b.finish_left numbers ?', 'b.finish_left'),
                ('invoke b.release numbers ?\n    continue', 'live'),
                ('invoke other.push(numbers,other.Item(1)) ?', 'expected other.Numbers'),
            ]:
                with self.subTest(body=body):
                    (work / 'policy.vive').write_text(source + f'  for i in ..limit\n    {body}\n  return true\n')
                    with self.assertRaisesRegex(Diagnostic, error):
                        request('api', path=entry)

    def test_imports_recheck_visibility_modes_and_unused_bodies(self):
        with workspace() as work:
            entry = stage(work, 'imported')
            policy = work / 'policy.vive'
            for text in [POLICY.replace('pub fn fill', 'fn fill'),
                         POLICY.replace('edit numbers', 'take numbers'),
                         POLICY.replace('"bag.vive"', '"absent.vive"'),
                         POLICY + '\nfn unused():word => missing\n']:
                with self.subTest(policy=text):
                    policy.write_text(text)
                    with self.assertRaises(Diagnostic):
                        request('api', path=entry)

    def test_private_storage_cannot_cross_host_boundary(self):
        with workspace() as work:
            stage(work, 'imported')
            result = subprocess.run([BIN / 'nativeC', 'export', work / 'policy.vive', 'fill', 'vive_fill'],
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('not mobile', result.stderr)

    def test_index_write_does_not_change_loop_progress(self):
        with workspace() as work:
            entry = stage(work, 'imported')
            policy = work / 'policy.vive'
            policy.write_text(POLICY.replace('  return true', '    i = word.max\n    continue\n  return true'))
            replay(self, entry, 'imported')
