"""Replay the frozen effect decisions on current linked file declarations."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, request

CASES = json.loads((Path(__file__).resolve().parents[1] / 'effects/imported-bounds/CASES.json').read_text())['cases']
LEAF = 'pub domain N = 0..=7\npub fn leaf(x:N):N !{spawn} => x\n'
RELAY = 'pub fn relay(x:N):N !{spawn} => leaf(x)\n'
ENTRY = 'import lib\npub fn run(x:lib.N):lib.N !{spawn} => lib.relay(x)\n'


class ImportedEffectBounds(unittest.TestCase):
    def test_public_and_private_bounds_survive_import(self):
        private = 'fn relay(x:N):N => leaf(x)\npub fn wrapper(x:N):N !{spawn} => relay(x)\n'
        clients = [
            (RELAY.replace(' !{spawn}', ''), ENTRY),
            (RELAY, ENTRY),
            (private, ENTRY.replace('lib.relay', 'lib.wrapper')),
            (RELAY.replace('!{spawn}', '!{}'), ENTRY),
            (RELAY, ENTRY.replace(' !{spawn}', '')),
        ]
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            for case, (relay, entry) in zip(CASES, clients, strict=True):
                (root/'lib.vive').write_text(LEAF + relay)
                (root/'entry.vive').write_text(entry)
                for check in case['checks']:
                    path = root/check['source']
                    with self.subTest(case=case['id'], file=path.name):
                        if not check['expected']['exit']:
                            request('check', path=path)
                        else:
                            with self.assertRaises(Diagnostic) as caught:
                                request('check', path=path)
                            problem = caught.exception
                            self.assertEqual(problem.code, check['expected']['diagnostic'])
                            self.assertEqual(problem.record()['phase'], 'core-admission')
                            self.assertIn('requires !{spawn}', problem.message)
                            self.assertIsNone(problem.token.column)

    def test_public_omission_leaves_pure_frames_unannotated(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root/'lib.vive').write_text(LEAF.replace(' !{spawn}', ''))
            (root/'entry.vive').write_text(ENTRY.replace(' !{spawn}', '').replace('lib.relay', 'lib.leaf'))
            for file, name in (('lib.vive', 'leaf'), ('entry.vive', 'run')):
                fn, = request('api', path=root/file)['functions']
                self.assertEqual(fn['name'], name)
                self.assertNotIn('!{}', fn['frame'])
            self.assertEqual(request('run', path=root/'entry.vive', entry='run', inputs=[3])['observation']['result'], 3)
