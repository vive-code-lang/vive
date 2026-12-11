"""Use the checked variant-results provider for authored owning envelopes."""
from pathlib import Path
import unittest

from surface.tests.fixtures.core import provider_interface
from surface.tests.native import Provider, check

ROOT = Path(__file__).resolve().parents[3]
PROVIDER = ROOT / 'surface/tests/libraries/variant-results/provider.vive'


class VariantResultCase(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.provider = Provider.for_source(PROVIDER, provider_interface(PROVIDER))

    def checked(self, source):
        return check(source, self.provider, source_profile='readonly-bytes')
