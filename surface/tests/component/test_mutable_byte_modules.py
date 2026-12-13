"""Imported byte helpers retain nominal types, edit roles and visible effects."""
import json

from surface.tests.fixtures.mutable_views import MUTABLE, ReborrowClient

CASES = json.loads((MUTABLE.parent / 'mutable-byte-modules/CASES.json').read_text())


class MutableByteModules(ReborrowClient):
    def test_explicit_calls_preserve_the_reborrow_observations(self):
        self.check_client(self.source, CASES)

    def test_same_range_does_not_erase_the_imported_domain(self):
        source = self.source + """
domain Value = 0..=511
pub fn bad(input, local:Value):Result<byte_reborrow.Word,byte_reborrow.Code>
  return byte_reborrow.whole(edit input, local, 0)?
"""
        self.rejects(self.client(source), 'expected byte_reborrow.Value, found Value')

    def test_private_helpers_and_unselected_workers_stay_private(self):
        for name in ('read_value', 'observe', 'store', 'store_byte'):
            with self.subTest(name=name):
                source = self.source + f'pub fn bad(data:bytes):word => byte_reborrow.{name}(data)?\n'
                self.rejects(self.client(source), f"unexpected qualified name 'byte_reborrow.{name}'")

    def test_an_imported_edit_requires_a_mutable_borrow_and_an_edit_argument(self):
        source = self.source.replace('whole(edit input, a, b)', 'whole(input, a, b)')
        self.rejects(self.client(source), 'edit input:mutbytes')
        source = self.source + """
pub fn bad(data:bytes):Result<byte_reborrow.Word,byte_reborrow.Code>
  return byte_reborrow.whole(edit data, 0, 0)?
"""
        self.rejects(self.client(source), 'expected mutbytes, found bytes')
