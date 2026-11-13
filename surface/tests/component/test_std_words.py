"""Ordinary std.words API and nominal module reuse; runtime has literal tests."""
from contextlib import contextmanager
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/stdlib/words'


class StandardWords(unittest.TestCase):
    @contextmanager
    def project(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'std').mkdir()
            shutil.copy2(ROOT / 'surface/std/words.vive', root / 'std/words.vive')
            for name in ['client', 'policy']:
                shutil.copy2(HERE / (name + '.vive'), root / (name + '.vive'))
            yield root, root / 'client.vive'

    def test_exact_public_nominal_contracts_and_both_routes(self):
        with self.project() as (_, source):
            checked = load(source)
            self.assertFalse(checked.externals)
            self.assertEqual(set(checked.api()['functions']),
                {'total', 'count', 'find', 'window_total', 'window_count', 'window_find'})
            for entry in checked.api()['functions']:
                api = checked.api(entry)
                self.assertEqual(api['functions'][entry]['access'], {'input': 'view'})
                self.assertNotIn('policy.', str(api['domains']))
                Emitter(checked).program_export(entry)
                emit_shared(checked, entry)
            self.assertEqual(checked.api('total')['functions']['total']['result'], 'std.words.Value')
            self.assertEqual(checked.api('count')['functions']['count']['result'], 'std.words.Index')
            self.assertEqual(checked.api('find')['functions']['find']['result'], 'std.words.Match')

    def test_repeated_import_uses_same_defining_nominal_type(self):
        with self.project() as (_, source):
            before = load(source).api('find')
            source.write_text(source.read_text().replace('import std.words as w;',
                'import std.words as w; import std.words as again;').replace(
                'return w.find(input,key);', 'return again.find(input,key);'))
            self.assertEqual(load(source).api('find'), before)

    def test_same_bounds_do_not_authorize_foreign_key_type(self):
        with self.project() as (_, source):
            source.write_text(source.read_text()+
                'pub domain Foreign=0..18446744073709551615;'
                'pub invalid(view input:Words,key:Foreign)->w.Index{return w.count(input,key);}')
            with self.assertRaises(Diagnostic) as caught:
                load(source)
            self.assertEqual(caught.exception.code, 'S_TYPE')


if __name__ == '__main__':
    unittest.main()
