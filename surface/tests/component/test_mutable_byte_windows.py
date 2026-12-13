"""Nested mutable loans preserve the parent, evaluation order and visible edits."""
import json

from surface.tests.fixtures.mutable_views import ByteCalls, MUTABLE, native

CASES = json.loads((MUTABLE / 'windows/CASES.json').read_text())
SOURCE = (MUTABLE / 'loans.vive').read_text()
PROVIDER = (MUTABLE / 'typed.vive').read_text()


class MutableByteWindows(ByteCalls):
    def test_window_api_and_original_effects(self):
        path = self.project(SOURCE, typed=PROVIDER)
        self.signatures(path, CASES['api_literals'])
        lib = native(path.parent, CASES['entries'])
        for row in CASES['original_rows'] + CASES['additive_loop_rows']:
            with self.subTest(case=row['id']):
                self.replay(path, lib, row)

    def test_a_live_mutable_window_excludes_conflicting_parent_edits(self):
        path = self.project("""pub fn live(edit src:mutbytes)
  child:mutbytes := src[0..1]
  src[0] = 1
  child[0] = 2
""")
        self.rejects(path, 'live mutable window')

    def test_window_source_and_bounds_are_checked(self):
        self.rejects(self.project("pub fn bad(n:word)\n  child := n[0..1]\n"), 'contiguous sequence')
        source = SOURCE.replace('input[first..last]', 'input[0..18446744073709551616]', 1)
        self.rejects(self.project(source, typed=PROVIDER), 'does not fit in a word')
