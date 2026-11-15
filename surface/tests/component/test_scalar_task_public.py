"""Public visibility does not replace a worker's loaded-body purity checks."""
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tools import edit

PACKET=Path(__file__).resolve().parents[1]/'concurrency/public-workers'

class PublicWorkers(unittest.TestCase):
    def setUp(self): self.source=(PACKET/'source.vive').read_text()

    def test_root_public_and_imported_workers_keep_the_same_closed_contract(self):
        for model in (Checked(self.source),load(PACKET/'modules/entry.vive')):
            self.assertEqual(model.api('run')['functions']['run']['effects'],['spawn'])
            for emit in (lambda: Emitter(model).program_export('run'),lambda: emit_shared(model,'run')):
                core,_=emit()
                self.assertEqual(sum(s.strip().startswith('parallel ') for s in core.splitlines()),1)
                self.assertEqual(core.count('private proc surface_task_'),2)

    def test_public_pure_worker_retains_its_own_effect_free_api(self):
        model=Checked(self.source)
        self.assertNotIn('effects',model.api('left')['functions']['left'])
        self.assertEqual(model.required_effects['left'],())
        self.assertTrue(model.functions['left'].public)

    def test_public_body_cannot_hide_transitive_declared_spawn_authority(self):
        source=self.source.replace('pub checked_operand(value:Work,mode:Mode)->Result[Work,AppError] {','pub checked_operand(value:Work,mode:Mode)->Result[Work,AppError] !{spawn} {')
        with self.assertRaises(Diagnostic) as caught: Checked(source)
        self.assertEqual(caught.exception.code,'S_EFFECT')

    def test_declared_spawn_on_public_worker_is_not_a_pure_contract(self):
        source=self.source.replace('pub left(n:Work,seed:Work,mode:Mode)->Result[Work,AppError] {','pub left(n:Work,seed:Work,mode:Mode)->Result[Work,AppError] !{spawn} {')
        with self.assertRaises(Diagnostic) as caught: Checked(source)
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')

    def test_imported_public_body_keeps_its_authority_bound(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            for path in (PACKET/'modules').glob('*.vive'): shutil.copy(path,root/path.name)
            worker=root/'workers.vive'
            text=worker.read_text().replace('pub checked_operand(value:Work,mode:Mode)->Result[Work,AppError] {','pub checked_operand(value:Work,mode:Mode)->Result[Work,AppError] !{spawn} {')
            worker.write_text(text)
            with self.assertRaises(Diagnostic) as caught:load(root/'entry.vive')
            self.assertEqual(caught.exception.code,'S_EFFECT')

    def test_valid_imported_spawn_contract_still_cannot_be_a_pure_worker(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            for path in (PACKET/'modules').glob('*.vive'): shutil.copy(path,root/path.name)
            worker=root/'workers.vive';text=worker.read_text()
            for signature in ('pub checked_operand(value:Work,mode:Mode)->Result[Work,AppError]', 'pub left(n:Work,seed:Work,mode:Mode)->Result[Work,AppError]', 'pub right(m:Work,seed:Work,mode:Mode)->Result[Work,AppError]'):
                text=text.replace(signature+' {',signature+' !{spawn} {')
            worker.write_text(text)
            with self.assertRaises(Diagnostic) as caught:load(root/'entry.vive')
            self.assertEqual(caught.exception.code,'S_UNSUPPORTED')

    def test_module_body_change_invalidates_editor_without_api_change(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            for path in (PACKET/'modules').glob('*.vive'): shutil.copy(path,root/path.name)
            entry=root/'entry.vive';before=edit.inspect(entry,'run');api=load(entry).api('run')
            worker=root/'workers.vive'
            worker.write_text(worker.read_text().replace('if mode == 1 { return Err(0); }','if mode == 1 { return Err(1); }'))
            self.assertEqual(load(entry).api('run'),api)
            self.assertNotEqual(edit.inspect(entry,'run')['revision'],before['revision'])
            with self.assertRaises(edit.EditError) as caught:edit.apply(entry,'run',before['revision'],before['body'])
            self.assertEqual(caught.exception.code,'E_STALE')
