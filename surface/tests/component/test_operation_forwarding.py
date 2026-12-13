"""Compare private typed forwarders with their provider and the independent exit table."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.operations.whole_read.staged.check import qualify
from surface.tools.context import inspect
from surface.tools.native_frontend import Diagnostic, request

ROOT = Path(__file__).resolve().parents[3]
CLIENT = ROOT / 'surface/tests/operations/source/forward.vive'
PROVIDER = ROOT / 'core/bench/resource/owned-read/protocol.vive'


def declarations(*args):
    rows = json.loads(subprocess.check_output([ROOT / 'core/.lake/build/bin/declarations', *args]))
    return {p['name']: p['formals'] for p in rows['procedures']}


class OperationForwarding(unittest.TestCase):
    def test_staged_calls_preserve_duties_through_all_four_paths(self):
        with tempfile.TemporaryDirectory() as directory:
            qualify(Path(directory))

    def test_both_exits_and_anchors_match_the_provider(self):
        roles = json.loads(CLIENT.with_name('roles.json').read_text())['procedures']
        provider = declarations(PROVIDER)
        self.assertEqual(provider.keys(), roles.keys())
        client = declarations('--within', CLIENT)
        for name, edges in roles.items():
            with self.subTest(operation=name):
                for edge, live in edges.items():
                    self.assertEqual([f['name'] for f in provider[name] if f[edge]], live)
                # These two operands are literals. All other slots keep their
                # types, loan anchors, order and occupancy on both exits.
                self.assertEqual(client[name], [f for f in client['p.' + name]
                                                if f['name'] not in ('allow', 'value')])

    def test_editor_sees_private_duties_without_exporting_them(self):
        self.assertFalse(request('api', path=CLIENT)['functions'])
        with self.assertRaisesRegex(Diagnostic, 'private'):
            request('api', path=CLIENT, entry='target_first')
        frame = inspect(CLIENT, 'target_first')['functions']['target_first']
        self.assertEqual(frame['success'], [['data', 'buffer<word>'], ['late', 'p.LateAck@slot']])
        self.assertEqual(frame['failure'], [['both', 'p.Read<p.Both>@slot']])
        self.assertFalse(frame['public'])

    def test_shadowing_issuer_visibility_and_refusal_duties(self):
        source = CLIENT.read_text()
        for old, new, reason in [
            ('p.submit(.., allow', 'submit(.., allow', 'allow'),
            ('p.close_ready(..)', 'p.fixture_ready(..)', 'fixture_ready'),
            ('! ready data', '! data', "'ready' must be vacant"),
        ]:
            with self.subTest(change=new), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=CLIENT, source=source.replace(old, new))

    def test_provider_spelling_does_not_rebind_builtin(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'client.vive'
            path.with_name('provider.vive').write_text(
                'pub proc drop(n:word, out?:word) ok n out err n\n  set out 17\n  return ok\nend\n')
            source = 'import "provider.vive" as p\npub fn run(n:word) -> out:word\n  invoke p.drop(..)?\n'
            path.write_text(source)
            observed = request('run', path=path, entry='run', inputs=[5])['observation']
            self.assertEqual(observed, dict(status='ok', result=17))
            with self.assertRaisesRegex(Diagnostic, 'drop'):
                request('check', path=path, source=source.replace('p.drop', 'drop'))
