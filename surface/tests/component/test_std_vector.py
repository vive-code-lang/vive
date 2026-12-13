"""A split transfers an independent suffix and preserves the prefix on refusal."""
from surface.tests.fixtures.vector import VectorCases


class StandardVector(VectorCases):
    def test_split_failures_and_guard_cleanup(self):
        self.replay('vector', 'split')

    def test_swap_clear_and_truncate_on_populated_buffers(self):
        self.replay('vector-edits', 'edits')

    def test_transfer_grants_match_two_distinct_vectors(self):
        self.refuses('fn wrong(edit vec:buffer<word>)\n  v.append(edit vec, edit vec)?',
                     'duplicate slot')
        self.refuses('fn wrong(edit vec:buffer<word>, edit other:buffer<u8>)\n  v.append(edit vec, edit other)?',
                     "matches both 'word' and 'u8'")
        self.refuses('import std.vector_transfer (move_reserved)', "does not export 'move_reserved'")
