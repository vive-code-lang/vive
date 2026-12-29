# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Review layouts that affect checked workers but not their public frames."""
from pathlib import Path
import tempfile
import unittest

from core.tools.packages.comparison import review
from surface.tests.editing.package_replay import package


class PackageLayouts(unittest.TestCase):
    def setUp(self):
        self.old = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.new = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def test_private_layout_changes_only_the_concrete_application(self):
        for root, ty in ((self.old, 'u16'), (self.new, 'u32')):
            package(root, 'prices').write_text(
                f'record Cell n:{ty} derive copy forget\n'
                'fn width<T>():word => sizeof<T>()\n'
                'pub fn price():word => width<Cell>()\n'
                'pub fn other():word => width<u8>()\n'
                'pub fn total():word => price()\n')
        report = review(self.old / 'prices', self.new / 'prices', explain_calls=True, explain_steps=True)
        # The result moves from 2 to 4 without changing the checked call or the open sizeof.
        self.assertEqual(report['changed_workers'], ['prices@1/lib.vive::price'])
        self.assertEqual(report['affected_callers'], ['prices@1/lib.vive::total'])
        for field in ('changed_contracts', 'changed_effects', 'changed_direct_calls', 'changed_steps'):
            self.assertFalse(report[field], field)

    def test_transitive_alignment_in_a_bounded_worker(self):
        for root, alignment in ((self.old, 8), (self.new, 16)):
            package(root, 'prices').write_text(
                f'record Cell align {alignment} n:u16 derive copy forget\n'
                'record Block<T> cells:Cell[2] item:T derive copy forget\n'
                'pub fn price<T>(edit child:mutslice<word>):word => alignof<Block<T>>()\n')
            package(root, 'shop', 'prices').write_text(
                'import prices (price)\n'
                'pub fn buy():word\n'
                '  using data:buffer<word> := ..0\n'
                '  return price<u8>(edit data[..])\n')
        report = review(self.old / 'shop', self.new / 'shop')
        self.assertIn('prices@1/lib.vive::price', report['changed_workers'])
        self.assertIn('shop@1/lib.vive::buy', report['affected_callers'])

    def test_signature_and_dispatch_selector_without_a_call(self):
        for root, ty in ((self.old, 'u16'), (self.new, 'u32')):
            package(root, 'prices').write_text(
                f'record Cell n:{ty} derive copy forget\n'
                'fn inspect(row:&Cell):word => 7\n'
                'pub fn price<T>():word => 1\n'
                'fn special():word => 2\n'
                'bind price<Cell> special\n')
        report = review(self.old / 'prices', self.new / 'prices')
        self.assertCountEqual(report['changed_workers'], ['prices@1/lib.vive::inspect', 'prices@1/lib.vive::price'])

    def test_unrelated_types_and_field_locations_are_not_dependencies(self):
        for root, ty in ((self.old, 'u16'), (self.new, 'u32')):
            # Move the used field's diagnostic location, keeping all worker lines fixed.
            rows = ['# price units\n', 'record Cell n:u16 derive copy forget\n']
            if root == self.new:
                rows.reverse()
            package(root, 'prices').write_text(''.join(rows) +
                f'record Spare n:{ty} derive copy forget\n'
                'fn width<T>():word => sizeof<T>()\n'
                'pub fn price():word => width<Cell>()\n')
            package(root, 'shop', 'prices').write_text(
                'import prices (price)\n'
                f'record Cell n:{ty} derive copy forget\n'
                'pub fn buy():word => price()\n')
        report = review(self.old / 'shop', self.new / 'shop')
        self.assertEqual(report['changed_workers'], [])
        self.assertEqual(report['affected_callers'], [])


if __name__ == '__main__':
    unittest.main()
