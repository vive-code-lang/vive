"""A copied replacement leaves the original scalar arguments available."""
from surface.tests.fixtures.vector import VectorCases, mask, roles


class VectorReplace(VectorCases):
    def test_displaced_word_has_a_fresh_success_slot(self):
        vec, index, item, previous = roles()['vector_replace_word']
        for live in (vec, index, item):
            self.assertEqual(mask(live), (True, True, True))
        self.assertEqual(mask(previous), (False, True, False))
        self.refuses('fn wrong(edit vec:buffer<word>, i:word)\n  invoke vector_replace_word vec i i i?',
                     'must be vacant')

    def test_missing_indices_repeat_and_later_edits(self):
        self.replay('vector-replace', 'replace')
