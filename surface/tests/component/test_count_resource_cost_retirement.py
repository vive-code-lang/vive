"""Actual retirement wrapper against owned files and controlled scan failures.

No compiler/native target, process launch, private receipt or active output is
used. Persistent uncertainty and changed ownership must preserve the file.
"""
from importlib import import_module
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

runtime = import_module('surface.authoring.count-resource.runtime')
UNKNOWN = 'cannot inspect same-UID process identity before output retirement: 123'


class RetirementTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name).resolve()
        self.path = self.directory / 'owned.bin'
        self.path.write_text('unexecuted fixture\n'); self.path.chmod(0o700)
        self.receiver = runtime.Qualifier.__new__(runtime.Qualifier)
        r = self.receiver
        r.out = self.directory; r.owned = [self.path]; r.retired = set()
        r.binary_facts = {self.path: r.binary_identity(self.path)}
        r.data = dict(cleanup=[], retirement_inspection_retries=[])
        self.snapshots = []
        r.save = lambda: self.snapshots.append(json.loads(json.dumps(r.data)))

    def test_transient_unknown_reinspects_before_retiring(self):
        with patch.object(runtime.rt, 'active_consumers', side_effect=[ValueError(UNKNOWN), []]) as scan, \
             patch.object(runtime.time, 'sleep') as sleep:
            self.receiver.retire(self.path, 'test')
        self.assertEqual(scan.call_count, 2)
        sleep.assert_called_once_with(0.025)
        self.assertFalse(self.path.exists())
        self.assertEqual(len(self.receiver.data['cleanup']), 1)
        self.assertTrue(self.receiver.data['cleanup'][0]['absent'])
        self.assertEqual(len(self.receiver.data['retirement_inspection_retries']), 1)
        self.assertEqual(self.snapshots[0]['cleanup'], [])

    def test_persistent_unknown_keeps_file(self):
        with patch.object(runtime.rt, 'active_consumers', side_effect=ValueError(UNKNOWN)) as scan, \
             patch.object(runtime.time, 'sleep') as sleep:
            with self.assertRaisesRegex(ValueError, 'cannot inspect'):
                self.receiver.retire(self.path, 'test')
        self.assertEqual(scan.call_count, 4)
        self.assertEqual(sleep.call_count, 3)
        self.assertTrue(self.path.exists())
        self.assertEqual(self.receiver.retired, set())
        self.assertEqual(self.receiver.data['cleanup'], [])

    def test_known_consumer_after_unknown_keeps_file(self):
        with patch.object(runtime.rt, 'active_consumers', side_effect=[ValueError(UNKNOWN), [321]]), \
             patch.object(runtime.time, 'sleep'):
            with self.assertRaisesRegex(ValueError, 'active consumers'):
                self.receiver.retire(self.path, 'test')
        self.assertTrue(self.path.exists())
        self.assertEqual(self.receiver.retired, set())
        self.assertFalse(self.receiver.data['cleanup'][0]['removed'])

    def test_other_inspection_failure_is_not_retried(self):
        with patch.object(runtime.rt, 'active_consumers', side_effect=ValueError('other failure')) as scan, \
             patch.object(runtime.time, 'sleep') as sleep:
            with self.assertRaisesRegex(ValueError, 'other failure'):
                self.receiver.retire(self.path, 'test')
        self.assertEqual(scan.call_count, 1)
        sleep.assert_not_called()
        self.assertTrue(self.path.exists())

    def test_replacement_during_pause_is_retained(self):
        def replace(_):
            replacement = self.path.with_suffix('.replacement')
            replacement.write_text('different owned fixture\n'); replacement.chmod(0o700)
            replacement.replace(self.path)
        with patch.object(runtime.rt, 'active_consumers', side_effect=[ValueError(UNKNOWN), []]) as scan, \
             patch.object(runtime.time, 'sleep', side_effect=replace):
            with self.assertRaisesRegex(ValueError, 'identity changed'):
                self.receiver.retire(self.path, 'test')
        self.assertEqual(scan.call_count, 1)
        self.assertEqual(self.path.read_text(), 'different owned fixture\n')
        self.assertEqual(self.receiver.retired, set())


if __name__ == '__main__':
    unittest.main()
