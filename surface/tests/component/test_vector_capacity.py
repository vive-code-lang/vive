"""Length and capacity borrow the same owner across resize and transfer."""
from surface.tests.fixtures.vector import VectorCases, mask, roles


class VectorCapacity(VectorCases):
    def test_queries_borrow_the_owner_on_both_exits(self):
        for name in ('vector_capacity', 'vector_len'):
            owner, size = roles()[name]
            self.assertEqual(owner['ty']['kind'], 'ref')
            self.assertEqual(mask(owner), (True, True, True))
            self.assertEqual(mask(size), (False, True, False))

    def test_floors_noops_and_refused_resize(self):
        self.replay('vector-capacity', 'capacity')
        self.replay('vector-shrink', 'shrink')

    def test_read_then_mutate_either_owner(self):
        self.replay('vector-views', 'views')
