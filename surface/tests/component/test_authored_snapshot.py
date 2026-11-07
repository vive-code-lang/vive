"""Checked snapshots remain bounded by model size, not Python recursion depth."""
from dataclasses import replace
import unittest
from unittest.mock import patch

from surface.compiler.authored_sites import AuthoredIndexError, _checked_snapshot
from surface.compiler.frontend import Checked
from surface.compiler.model import Node, Token


class AuthoredSnapshot(unittest.TestCase):
    def setUp(self):
        for name in ('subprocess.Popen', 'surface.compiler.core_interface.read_projection'):
            guard = patch(name, side_effect=AssertionError('Source-only snapshot launched a process/provider'))
            guard.start()
            self.addCleanup(guard.stop)

    def test_deep_continuations_compare_and_detect_leaf_mutation(self):
        checked = Checked('module deep; pub run() -> Bool { return true; }')
        node = checked.functions['run'].body[0]
        leaf = node.children[0]
        # Synthetic graph-only control: Source admission is tested separately.
        # This depth exceeds the accepted generated scope tree's nesting.
        for _ in range(1500):
            node = Node('if', Token('if', 1, 1), children=[leaf, [node], []])
        checked.functions['run'].body = [node]
        before = _checked_snapshot(checked)
        self.assertEqual(before, _checked_snapshot(checked))
        leaf.value = False
        self.assertNotEqual(before, _checked_snapshot(checked))

    def test_single_owner_selection_and_primitive_types_are_snapshotted(self):
        checked = Checked('module plain; pub run() -> Bool { return true; }')
        before = _checked_snapshot(checked)
        original = checked.single_owner_functions
        checked.single_owner_functions = ('run',)
        self.assertNotEqual(before, _checked_snapshot(checked))
        checked.single_owner_functions = original
        self.assertEqual(before, _checked_snapshot(checked))
        checked._ownership_validated = 1
        self.assertNotEqual(before, _checked_snapshot(checked))

    def test_alias_replacement_and_cycles_are_distinct(self):
        checked = Checked('module plain; pub run() -> Bool { return true; }')
        before = _checked_snapshot(checked)
        function = checked.functions['run']
        function.body[0] = replace(function.body[0])
        self.assertNotEqual(before, _checked_snapshot(checked))
        function.body.append(function.body)
        with self.assertRaises(AuthoredIndexError) as caught:
            _checked_snapshot(checked)
        self.assertEqual(caught.exception.reason, 'correspondence')


if __name__ == '__main__':
    unittest.main()
