"""Follow an offered owner through argument preparation, entry and settlement."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.modules.observe import check_vector
from surface.tests.native import Diagnostic, request

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/resources/take-helpers'
SOURCE = HERE / 'source.vive'
CASES = json.loads((HERE / 'CASES.json').read_text())


def check_source(source, rows):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        shutil.copyfile(HERE / 'policy.vive', root / 'policy.vive')
        work = root / source.parent.relative_to(HERE)
        work.mkdir(exist_ok=True)
        shutil.copyfile(source, work / SOURCE.name)
        check_vector(work, ROOT / CASES['observer'], rows)


class TakeHelpers(unittest.TestCase):
    def test_each_failure_site_preserves_the_physical_outcome(self):
        for recipe in CASES['accepted']:
            with self.subTest(source=recipe['source']):
                rows = [r for r in CASES['runtime'] if r['accepted'] == recipe['id']]
                check_source(HERE / recipe['source'], rows)

    def test_older_owner_survives_a_newer_transfer(self):
        directory = HERE / 'additive'
        packet = json.loads((directory / 'CASES.json').read_text())
        ordinary = [r for r in packet['runtime'] if not r.get('replace_once')]
        refused = [r for r in packet['runtime'] if r.get('replace_once')]
        check_source(directory / packet['source'], ordinary)
        check_source(directory / 'before-terminal-trap.vive', refused)

    def test_take_cannot_leak_duplicate_reuse_or_cross_nominal_types(self):
        for declaration, reason in [
            ('fn leak(take x:Numbers):Report => Refused(0, 0, 0)', 'must be vacant'),
            ('fn twice(take x:Numbers)\n  discard(move x)?\n  discard(move x)?', 'not definitely live'),
            ('fn reuse(take x:Numbers)\n  finish(move x, 0, false)?\n  push(edit x, 0)?', 'not definitely live'),
            ('resource Other backing:buffer<word>\nfn mix(take x:Other)\n  finish(move x, 0, false)?', 'Numbers'),
            ('fn unused():word => missing', 'missing'),
        ]:
            with self.subTest(declaration=declaration), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=SOURCE, source=SOURCE.read_text() + '\n' + declaration + '\n')

    def test_public_source_call_and_private_host_entry(self):
        signature, = request('signature', path=SOURCE, entry='finish')['signatures']
        self.assertFalse(signature['public'])
        self.assertEqual(signature['parameters'][0]['mode'], 'take')
        with self.assertRaises(Diagnostic) as caught:
            request('run', path=SOURCE, entry='finish', inputs=[0, 7, False])
        self.assertEqual(caught.exception.code, 'S_VISIBILITY')
        source = HERE / 'additive/import-public-take.vive'
        for guard, tag in [(False, 'Ok'), (True, 'Err')]:
            result = request('run', path=source, entry='run', inputs=[1, 7, 1, guard])
            self.assertEqual(result['observation']['result'], dict(tag=tag, payload=[0]))


if __name__ == '__main__':
    unittest.main()
