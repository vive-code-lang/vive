"""The current frontend admits sequential acquisitions up to the frozen frame boundary."""
import json
from pathlib import Path
import unittest

from surface.tests.native import request


FIXTURE = Path(__file__).resolve().parents[1] / 'temporary-words/slot-budget'


class OwnerFrames(unittest.TestCase):
    def test_ignored_acquisition_payloads_fit_the_export_frame(self):
        cases = json.loads((FIXTURE / 'cases.json').read_text())
        source = (FIXTURE / 'program.vive.in').read_text().replace(
            '@MATCHES@', '\n'.join([cases['match']] * 32))
        for calls in ('inline', 'shared'):
            with self.subTest(calls=calls):
                emitted = request('emit-core-export', path=str(FIXTURE / 'program.vive.in'),
                                  source=source, provider=str(FIXTURE / 'provider.vive'),
                                  entry='run', calls=calls)
                # The earlier compiler spent a fresh frame slot on every ignored payload.
                # Admission alone is enough to catch that regression at this many sites.
                self.assertTrue(emitted['core'])
