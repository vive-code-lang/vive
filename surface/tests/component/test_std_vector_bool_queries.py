"""A failed observation is distinct from empty and missing."""
import json
from pathlib import Path
import tempfile

from surface.tests.fixtures.core import collection_rows
from surface.tests.fixtures.vector import SEARCH, STDLIB, VectorCases


class StandardVectorBooleanQueries(VectorCases):
    def test_membership_and_emptiness_agree_with_resident_search(self):
        self.replay('vector-bool-queries', 'search', SEARCH)

    def test_refused_length_stops_both_queries(self):
        controls = STDLIB / 'vector-bool-queries/refusal/CASES.json'
        normal = STDLIB / 'vector/queries.vive'
        with tempfile.TemporaryDirectory() as directory:
            refused = Path(directory) / 'refused.vive'
            refused.write_text(normal.read_text().replace('return v.len(vec)?', 'fail'))
            for row in json.loads(controls.read_text())['rows']:
                path = normal if row['provider'] == 'normal' else refused
                with self.subTest(case=row['id']):
                    self.assertEqual(collection_rows(path, [row], entry=row['entry']),
                                     [row['reference_expected']])
