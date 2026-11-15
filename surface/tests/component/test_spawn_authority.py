"""Public effect contracts and acyclic call authority; no spawned execution yet."""
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Checked, Diagnostic
from surface.compiler.modules import load
from surface.tools import edit

SOURCE = '''module authority;
pub domain N=0..7;
worker(x:N)->N !{spawn} { return x; }
relay(x:N)->N { return worker(x); }
pub run(x:N)->N !{spawn} { return relay(x); }
pub pure(x:N)->N { return x; }
'''


class SpawnAuthority(unittest.TestCase):
    def test_public_api_exposes_authority_without_changing_pure_sibling(self):
        model = Checked(SOURCE)
        self.assertEqual(model.api('run')['functions']['run']['effects'], ['spawn'])
        self.assertNotIn('effects', model.api('pure')['functions']['pure'])
        self.assertEqual(model.required_effects['relay'], ('spawn',))
        pure = Checked(SOURCE.replace(' !{spawn}', '').replace('return worker(x);', 'return x;'))
        self.assertEqual(model.api('pure'), pure.api('pure'))
        self.assertNotEqual(model.api('run')['fingerprint'], pure.api('run')['fingerprint'])

    def test_public_or_explicit_private_purity_cannot_hide_call_authority(self):
        for source in (SOURCE.replace('pub run(x:N)->N !{spawn}', 'pub run(x:N)->N'),
                       SOURCE.replace('relay(x:N)->N {', 'relay(x:N)->N !{} {')):
            with self.subTest(source=source), self.assertRaises(Diagnostic) as caught:
                Checked(source)
            self.assertEqual(caught.exception.code, 'S_EFFECT')

    def test_explicit_empty_contract_is_fingerprinted(self):
        original = Checked('module a; pub domain N=0..7; pub run(x:N)->N {return x;}').api()
        empty = Checked('module a; pub domain N=0..7; pub run(x:N)->N !{} {return x;}').api()
        self.assertEqual(empty['functions']['run']['effects'], [])
        self.assertNotEqual(original['fingerprint'], empty['fingerprint'])

    def test_module_calls_retain_effects_and_editor_uses_actual_body(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root/'lib.vive').write_text('module lib; pub domain N=0..7; pub work(x:N)->N !{spawn} {return x;}')
            path = root/'main.vive'
            text = 'module main; import lib; pub run(x:lib.N)->lib.N !{spawn} {return lib.work(x);}'
            path.write_text(text)
            model = load(path)
            self.assertEqual(model.api('run')['functions']['run']['effects'], ['spawn'])
            before = edit.inspect(path, 'run')
            self.assertEqual(before['body'], '{return lib.work(x);}')
            edit.apply(path, 'run', before['revision'], '{return x;}')
            self.assertEqual(load(path).api(), model.api())
            path.write_text(text.replace(' !{spawn}', ''))
            with self.assertRaises(Diagnostic) as caught: load(path)
            self.assertEqual(caught.exception.code, 'S_EFFECT')
