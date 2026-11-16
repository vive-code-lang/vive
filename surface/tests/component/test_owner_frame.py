"""An ignored acquisition payload still gets its domain check without occupying a binding."""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tools.native_frontend import request


FIXTURE = Path(__file__).resolve().parents[1] / 'temporary-words/slot-budget'
REFERENCE = FIXTURE.parents[3] / 'core/.lake/build/bin/nativeC'


class OwnerFrames(unittest.TestCase):
    def test_sequential_acquisitions_fit_the_frame_and_validate_ignored_errors(self):
        cases = json.loads((FIXTURE / 'cases.json').read_text())
        template = (FIXTURE / 'program.vive.in').read_text()
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / 'source.vive'
            source.write_text(template.replace('@MATCHES@', '\n'.join([cases['match']] * 32)))
            for mode in ('inline', 'shared'):
                with self.subTest(mode=mode):
                    output = request('emit-core-export', path=str(source), entry='run', calls=mode,
                                     profile='readonly-bytes', provider=str(FIXTURE / 'provider.vive'),
                                     providerOptions={'outputDirectory': str(root)})
                    core = root / (mode + '.vive')
                    core.write_text(output['core'])
                    for case in cases['cases']:
                        result = subprocess.check_output(
                            [REFERENCE, 'reference', core, output['core_entry'], str(case['input'])],
                            text=True)
                        self.assertEqual(json.loads(result), case['reference'])
