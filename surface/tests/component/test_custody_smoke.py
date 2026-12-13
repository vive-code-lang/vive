"""Observed file identity and publication at each exit of the checked custody client."""
import json
import subprocess
import unittest

from surface.tests.component.custody_support import CLIENT, PACKET
from surface.tests.fixtures.core import collection_rows
from surface.tests.fixtures.loop_cleanup import controls
from surface.tests.fixtures.packages import workspace
from surface.tests.fixtures.scope_recovery import build, model, stage


class CustodySmoke(unittest.TestCase):
    def test_counted_shadow_and_failure_paths_keep_one_file_identity(self):
        suite = json.loads((PACKET / 'native-smoke.json').read_text())
        with workspace() as work:
            path, provider = stage(work, 'main', source=CLIENT)
            observer = path.with_name('observe.vive')
            binary = build(observer, provider, 'Count')
            for row in suite['cases']:
                with self.subTest(case=row['id']):
                    script = dict(suite['controls'], **row['control_changes'])
                    returned = row['result'][0] != 'Trap'
                    words = [int(row['result'][0] == 'Err'), row['result'][1]] if returned else []
                    native_words = [*words, 0] if returned else []
                    args = controls.inputs(dict(inputs=[*row['inputs'], 0, 0], provider=script))
                    native = json.loads(subprocess.check_output([binary, *map(str, args)]))
                    self.assertEqual(native['ok'], returned)
                    self.assertEqual(native['words'], native_words)
                    self.assertEqual(native['outputs_after'], native_words if returned else [91, 92, 93])
                    self.assertEqual(native['events'], row['events'])
                    self.assertEqual([native[k] for k in ('acquisitions', 'finalizations', 'live')], [1, 1, 0])
                    self.assertTrue(native['physical']['read_and_close_use_exact_opened_file'])
                    model(provider, script)
                    ref, = collection_rows(observer, [row], entry='project')
                    self.assertEqual(ref['status'], 'returned' if returned else 'trap')
                    self.assertEqual(ref['words'], words)
                    self.assertIsNone(ref['fault'])


if __name__ == '__main__':
    unittest.main()
