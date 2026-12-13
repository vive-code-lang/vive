"""Compare resident reads with a search and keep the result after editing both roots."""
from surface.tests.fixtures.core import collection_rows
from surface.tests.fixtures.vector import SEARCH, STDLIB, VectorCases


class StandardVectorResidentFind(VectorCases):
    def test_explicit_resident_and_shared_search_agree(self):
        self.replay('vector-find-resident', 'search', SEARCH)

    def test_saved_position_and_word_survive_two_owner_edits(self):
        cases = [{'inputs': [11, 22]}, {'inputs': [22, 22]}]
        rows = collection_rows(STDLIB / 'vector/queries.vive', cases, entry='paired')
        self.assertEqual([r['words'] for r in rows], [[1, 22], [0, 22]])
        self.assertEqual([r['elements_held'] for r in rows], [0, 0])
