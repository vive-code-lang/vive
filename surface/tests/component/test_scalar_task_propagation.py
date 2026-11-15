"""Exact application-error forwarding stays inside the settled pure worker call."""
from pathlib import Path
import unittest
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/result-propagation'

class WorkerPropagation(unittest.TestCase):
    def setUp(self): self.source=(PACKET/'source.vive').read_text()

    def test_pure_helpers_propagate_without_an_extra_launch(self):
        model=Checked(self.source)
        self.assertEqual(model.required_effects['checked_operand'],())
        self.assertEqual(model.required_effects['left'],())
        for emit in (lambda: Emitter(model).program_export('run'),lambda: emit_shared(model,'run')):
            core,_=emit()
            self.assertEqual(sum(line.strip().startswith('parallel ') for line in core.splitlines()),1)
            self.assertEqual(core.count('private proc surface_task_'),2)

    def test_identical_error_bounds_do_not_replace_nominal_error_identity(self):
        source=self.source.replace('domain AppError = 0..1;','domain AppError = 0..1; domain OtherError = 0..1;')
        source=source.replace('checked_operand(value:Work,mode:Mode)->Result[Work,AppError]', 'checked_operand(value:Work,mode:Mode)->Result[Work,OtherError]')
        with self.assertRaises(Diagnostic) as caught: Checked(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_propagation_does_not_hide_declared_helper_effects(self):
        source=self.source.replace('checked_operand(value:Work,mode:Mode)->Result[Work,AppError] {', 'checked_operand(value:Work,mode:Mode)->Result[Work,AppError] !{spawn} {')
        with self.assertRaises(Diagnostic) as caught: Checked(source)
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')

    def test_task_parent_propagation_still_requires_exact_error_identity(self):
        source=self.source.replace('        checked:Wide := Wide(Small(guard));','        value := foreground?;\n        checked:Wide := Wide(Small(guard));')
        with self.assertRaises(Diagnostic) as caught: Checked(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_scalar_setup_does_not_acquire_early_error_return(self):
        source=self.source.replace('    scope jobs {','    ready := setup(n)?;\n    scope jobs {')
        source+='\nsetup(value:Work)->Result[Work,SpawnError] { return Ok(value); }\n'
        with self.assertRaises(Diagnostic) as caught: Checked(source)
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')
