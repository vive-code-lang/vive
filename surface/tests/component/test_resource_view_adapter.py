"""A nominal view can borrow its backing but cannot grant edits or ownership."""
from importlib import import_module
from pathlib import Path
import tempfile
import unittest

from surface.tests.fixtures.core import collection_rows
from surface.tests.native import Diagnostic, request

packet = import_module('surface.tests.resources.nominal-views.check')


class ResourceViewAdapter(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        work = Path(temp.name)
        for file in packet.HERE.glob('*.vive'):
            (work / file.name).write_bytes(file.read_bytes())
        self.source = work / 'observe.vive'
        self.policy = work / 'policy.vive'
        self.body = self.policy.read_text()

    def test_a_read_only_owner_cannot_authorize_a_write_or_take(self):
        body = 'return counts(&queue.backing, size, limit)?'
        for effect in ('d.clear(edit queue.backing)?', 'finish(move queue)?'):
            self.policy.write_text(self.body.replace(body, effect + '\n    return 0, 0'))
            with self.subTest(effect=effect), self.assertRaisesRegex(Diagnostic, 'read-only'):
                request('check', path=self.source)

    def test_the_same_backing_does_not_unify_nominal_inputs(self):
        self.policy.write_text(self.body.replace('inspect_mirror(mirror, 1)', 'inspect(mirror, 1, 2)'))
        with self.assertRaisesRegex(Diagnostic, 'Queue.*Mirror'):
            request('check', path=self.source)

    def test_borrowing_the_wrong_live_owner_changes_capacity(self):
        row = next(c for c in packet.DATA['cases'] if c['inputs'][0] == 7)
        self.assertEqual(collection_rows(self.source, [row], entry='observe'), [row['reference_expected']])
        self.policy.write_text(self.body.replace('inspect_mirror(mirror, 1)', 'inspect(queue, 1, 2)'))
        changed = collection_rows(self.source, [row], entry='observe')[0]
        self.assertEqual(changed, {**row['reference_expected'], 'words': [0, 110, 1, 1122]})


if __name__ == '__main__':
    unittest.main()
