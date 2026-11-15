"""Scalar setup precedes the single terminal child scope."""
from pathlib import Path
import re
import unittest
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/scalar-prelude'

class ScalarPrelude(unittest.TestCase):
    def setUp(self): self.source=(PACKET/'source.vive').read_text()
    def checked(self, source=None):
        return Checked(self.source if source is None else source, source_profile=SourceProfile.READONLY_BYTES)

    def test_setup_composes_without_adding_another_launch(self):
        model=self.checked()
        self.assertEqual(model.functions['run'].body[-1].kind,'scalar_task')
        for emit in (lambda: Emitter(model).program_export('run'),lambda: emit_shared(model,'run')):
            core,_=emit()
            self.assertEqual(sum(s.strip().startswith('parallel ') for s in core.splitlines()),1)
            self.assertEqual(core.count('private proc surface_task_'),2)
            line,=[s.strip() for s in core.splitlines() if s.strip().startswith('parallel ')]
            actuals=[v for arm in line.split(' -> ')[0].removeprefix('parallel ').split(' | ') for v in arm.split()[1:]]
            self.assertEqual(len(actuals),len(set(actuals)))

    def test_scope_still_must_end_the_function(self):
        source=self.source.replace('    }\n}\n','    }\n    after := seed;\n}\n')
        with self.assertRaises(Diagnostic) as caught:self.checked(source)
        self.assertEqual(caught.exception.code,'S_SCOPE')

    def test_nested_scope_does_not_become_an_ordinary_if_statement(self):
        source=self.source.replace('    scope jobs {','    if mode == 0 { scope jobs {').replace('    }\n}\n','    } }\n    return Ok(0);\n}\n')
        with self.assertRaises(Diagnostic) as caught:self.checked(source)
        self.assertEqual(caught.exception.code,'S_SCOPE')

    def test_prelude_helper_closure_remains_pure(self):
        source=self.source.replace('captured:Wide := seed;','captured:Wide := relay(seed);')
        source+='\nrelay(x:Wide)->Wide { return effect(x); }\neffect(x:Wide)->Wide !{spawn} { return x; }\n'
        with self.assertRaises(Diagnostic) as caught:self.checked(source)
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')

    def test_prelude_early_return_is_outside_the_selected_profile(self):
        source=self.source.replace('    scope jobs {','    if mode == 1 { return Ok(seed); }\n    scope jobs {')
        with self.assertRaises(Diagnostic) as caught:self.checked(source)
        self.assertEqual(caught.exception.code,'S_SCOPE')

    def test_direct_task_use_in_prelude_is_not_a_scalar_setup_value(self):
        source=self.source.replace('captured:Wide := seed;','captured:Wide := await child;')
        with self.assertRaises(Diagnostic):self.checked(source)
