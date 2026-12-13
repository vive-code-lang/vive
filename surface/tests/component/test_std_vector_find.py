"""A first occurrence is relative to the selected window, even for duplicate keys."""
from surface.tests.fixtures.vector import SEARCH, STDLIB, VectorCases
from surface.tests.fixtures.word_resources import word_histories


class StandardVectorFind(VectorCases):
    def test_first_match_and_missing_words(self):
        word_histories(self, SEARCH, STDLIB / 'vector-find', entry='search')

    def test_query_and_window_share_a_key_type(self):
        self.refuses('import std.slice_match (slice_find)\n'
                     'fn wrong(data:word[], key:&u8)\n  hit := slice_find(data, key)?',
                     "matches both 'word' and 'u8'")
