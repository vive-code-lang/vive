"""Insertion returns the offered element on refusal. Removal returns it on success."""
from surface.tests.fixtures.vector import VectorCases, mask, roles


class StandardVectorMutations(VectorCases):
    def test_resident_transfer_follows_the_selected_exit(self):
        vec, index, offered = roles()['vector_insert']
        self.assertEqual(mask(offered), (True, False, True))
        self.assertEqual(mask(vec), (True, True, True))
        self.assertEqual(mask(index), (True, True, True))
        for name in ('vector_remove', 'vector_swap_remove'):
            self.assertEqual(mask(roles()[name][-1]), (False, True, False))

    def test_ordered_and_swapping_edits_including_denied_growth(self):
        self.replay('vector-mutations', 'mutate')
