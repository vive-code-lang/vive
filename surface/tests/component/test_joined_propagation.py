"""Forward settled copyable errors without changing the task join boundary."""
from pathlib import Path
import unittest
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared

PACKET=Path(__file__).resolve().parents[1]/'concurrency/joined-propagation'

class JoinedPropagation(unittest.TestCase):
    def setUp(self):self.source=(PACKET/'source.vive').read_text()

    def test_shared_error_contract_allows_ordinary_postjoin_forwarding(self):
        model=Checked(self.source)
        self.assertEqual(model.api('run')['functions']['run']['result'],{'Result':['Work','Fault']})
        for emit in (lambda:Emitter(model).program_export('run'),lambda:emit_shared(model,'run')):
            core,_=emit()
            self.assertEqual(sum(s.strip().startswith('parallel ') for s in core.splitlines()),1)
            self.assertEqual(core.count('private proc surface_task_'),2)

    def test_equal_bounds_do_not_replace_exact_nominal_error_identity(self):
        source=self.source.replace('domain Fault = 0..0;','domain Fault = 0..0; domain OtherFault=0..0;')
        source=source.replace('left(n:Work,seed:Work,refuse:Bool)->Result[Work,Fault]','left(n:Work,seed:Work,refuse:Bool)->Result[Work,OtherFault]')
        with self.assertRaises(Diagnostic) as caught:Checked(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_observation_is_not_a_settled_result_value(self):
        source=self.source.replace('a := foreground?;','a := child?;')
        with self.assertRaises(Diagnostic) as caught:Checked(source)
        self.assertEqual(caught.exception.code,'S_SCOPE')

    def test_matching_error_does_not_enable_prelude_propagation(self):
        source=self.source.replace('    scope jobs {','    prepared := setup(seed)?;\n    scope jobs {')
        source+='\nsetup(value:Work)->Result[Work,Fault] {return Ok(value);}\n'
        with self.assertRaises(Diagnostic) as caught:Checked(source)
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')
