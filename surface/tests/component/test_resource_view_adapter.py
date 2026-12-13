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
        old = 'return counts(&queue.backing, size, limit)?'
        callback = 'check := fn(view input:Queue)\n      d.clear(edit input.backing)?\n    check(queue)?'
        for statement, name, declaration in [
            ('d.clear(edit queue.backing)?', 'd.clear', 'fn inspect('),
            ('n := Count(d.pop_front(edit queue.backing)?)', 'd.pop_front', 'fn inspect('),
            ('finish(move queue)?', 'finish', 'fn inspect('),
            (callback, 'd.clear', 'fn(view input:Queue)'),
        ]:
            text = self.body.replace(old, statement + '\n    return 0, 0')
            self.policy.write_text(text)
            with self.subTest(statement=statement):
                with self.assertRaisesRegex(Diagnostic, 'read-only') as caught:
                    request('check', path=self.source)
                line = text[:text.index(declaration)].count('\n') + 1
                self.assertIn(f"'{name}' declares", caught.exception.message)
                self.assertIn(f'read-only at {self.policy}:{line}:', caught.exception.message)
                if name == 'd.clear':
                    self.assertIn('edit deq:d.Deque', caught.exception.message)

    def test_wrong_mode_on_a_frame_call_names_the_selected_operation(self):
        old = 'return counts(&queue.backing, size, limit)?'
        effect = 'invoke d.clear<word>(move queue.backing) either\n    return 0, 0'
        self.policy.write_text(self.body.replace(old, effect))
        with self.assertRaisesRegex(Diagnostic, r"d\.clear<word>\.deq"):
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
