"""Check ignored payloads at every sequential acquisition site."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.fixtures.core import BIN

FIXTURE = Path(__file__).resolve().parents[1] / 'temporary-words/slot-budget'
SITE = """  match acquire(tag)?
    Ok(item) => close_it(move item)
    Err(_) => goto next{i}
  next{i}:
"""


class OwnerFrames(unittest.TestCase):
    def test_sequential_acquisitions_fit_the_frame_and_validate_ignored_errors(self):
        cases = json.loads((FIXTURE / 'cases.json').read_text())
        template = (FIXTURE / 'typed.vive.in').read_text()
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'owners.vive'
            for sites in (32, 36):
                calls = ''.join(SITE.format(i=i) for i in range(sites))
                source.write_text(template.replace('@SITES@', calls))
                for case in cases['cases']:
                    with self.subTest(sites=sites, tag=case['input']):
                        result = subprocess.check_output(
                            [BIN / 'nativeC', 'reference', source, 'run', str(case['input'])], text=True)
                        self.assertEqual(json.loads(result), case['reference'])
