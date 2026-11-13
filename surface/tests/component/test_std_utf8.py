"""Ordinary UTF8 module contracts using explicit synthetic provider declarations.

Actual provider metadata and behavior are qualified separately by the UTF8 runner.
"""
from contextlib import contextmanager
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT/'surface/tests/libraries/utf8'


def library():
    def formal(name, kind, entry, ok, err):
        return dict(name=name,ty={'kind':kind},entry=entry,ok=ok,err=err,loanFrom=None)
    interface=dict(nominals=[],procedures=[dict(name='utf8_validate',params=[],orderParams=[],keyParams=[],
        formals=[formal('src','bytes',True,True,True),formal('valid','word',False,True,True),
                 formal('error','word',False,False,True)])])
    return CoreLibrary(ROOT/'core/std/utf8.vive',interface,
                       experimental_word_outcomes=True,source_byte_bindings=True)


class StandardUTF8(unittest.TestCase):
    @contextmanager
    def project(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory)
            (root/'std').mkdir()
            shutil.copy2(ROOT/'surface/std/utf8.vive',root/'std/utf8.vive')
            shutil.copy2(HERE/'modules/client.vive',root/'client.vive')
            yield root,root/'client.vive'

    def test_closed_nominal_contracts_and_both_routes(self):
        with self.project() as (_,source):
            checked=load(source,library())
            api=checked.api('validate')
            self.assertEqual(api['functions']['validate']['result'],'std.utf8.Validation')
            self.assertEqual(api['sums']['std.utf8.Validation'],
                [['Ok',['std.utf8.Count']],['Err',['std.utf8.Count','std.utf8.Step']]])
            self.assertEqual(api['domains']['std.utf8.Step'],[0,3])
            for entry in ['validate','valid','window']:
                self.assertEqual(checked.api(entry)['functions'][entry]['access'],{'input':'view'})
                Emitter(checked).program_export(entry)
                emit_shared(checked,entry)

    def test_repeated_import_keeps_type_identity(self):
        with self.project() as (_,source):
            before=load(source,library()).api('validate')
            source.write_text(source.read_text().replace('import std.utf8 as u;',
                'import std.utf8 as u;import std.utf8 as again;').replace(
                'return u.validate(input);','return again.validate(input);'))
            self.assertEqual(load(source,library()).api('validate'),before)

    def test_provider_is_explicit_and_private_binding_remains_hidden(self):
        with self.project() as (_,source):
            with self.assertRaises(Diagnostic):
                load(source)
            source.write_text(source.read_text()+'pub invalid(view input:Bytes)->u.Validation {'
                              'return u.utf8_validate(input);}')
            with self.assertRaises(Diagnostic) as caught:
                load(source,library())
            self.assertEqual(caught.exception.code,'S_VISIBILITY')


if __name__=='__main__':
    unittest.main()
