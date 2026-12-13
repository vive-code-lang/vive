"""Private and separately imported fill policies must preserve one nominal owner."""
import unittest

from surface.tests.fixtures.counted_collection import replay, stage
from surface.tests.fixtures.packages import workspace


class CountImportedHelpers(unittest.TestCase):
    def test_imported_and_private_policies(self):
        with workspace() as work:
            for place, forms in [('private', ('count', 'while')),
                                 ('imported', ('count', 'while', 'captured', 'alias'))]:
                for form in forms:
                    with self.subTest(place=place, form=form):
                        replay(self, stage(work, place, form), 'imported')
