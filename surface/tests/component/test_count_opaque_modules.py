"""A collection's defining module can fill its own opaque record."""
import unittest

from surface.tests.fixtures.counted_collection import replay, stage
from surface.tests.fixtures.packages import workspace


class CountOpaqueModules(unittest.TestCase):
    def test_one_owner_survives_counted_and_while_fills(self):
        with workspace() as work:
            for form in ('count', 'while', 'captured', 'alias'):
                with self.subTest(form=form):
                    replay(self, stage(work, 'defining', form), 'modules')
