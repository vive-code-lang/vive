"""Bare contextual tags cannot capture another module's scalar declarations."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

HERE = Path(__file__).resolve().parents[1]/'modules/lexical'


class ModuleLexical(unittest.TestCase):
    def test_dependency_scalar_names_remain_lexical(self):
        for root in ('entry.vive','clean.vive'):
            checked=load(HERE/root)
            for name in ('next','wrapped','bound','assigned','inferred_scalar'):
                self.assertEqual(checked.calls['units.'+name],{'units.Ok'})
            self.assertEqual(checked.calls['units.later'],{'units.Err'})
            self.assertEqual(checked.calls['units.through'],{'units.accept','units.Ok'})
            self.assertEqual(checked.calls['units.failed'],set())
            self.assertEqual(checked.calls['domaincase.wrapped'],set())
            self.assertEqual(checked.calls['qualified'],{'exposed.Ok'})
            self.assertEqual(checked.calls['qualified_err'],{'exposed.Err'})

    def test_unrelated_root_helpers_do_not_change_lowered_behavior(self):
        for strategy in ('inline','shared'):
            codes=[]
            for root in ('entry.vive','clean.vive'):
                checked=load(HERE/root)
                code,_=(Emitter(checked).program_export('wrapped') if strategy=='inline'
                        else emit_shared(checked,'wrapped'))
                codes.append(code)
            self.assertEqual(codes[0],codes[1])

    def test_missing_local_and_qualified_scalar_calls_do_not_become_constructors(self):
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            with self.subTest(case=case['id']),tempfile.TemporaryDirectory() as directory:
                root=Path(directory)
                for path in HERE.glob('*.vive'):shutil.copy(path,root/path.name)
                (root/'entry.vive').write_text(case['source'])
                for path,text in case['files'].items():(root/path).write_text(text)
                with self.assertRaises(Diagnostic) as caught:load(root/'entry.vive')
                self.assertEqual(caught.exception.code,case['diagnostic'])
                self.assertEqual(caught.exception.token.source,case['origin'])


if __name__=='__main__':unittest.main()
