"""Source-defined copyable outcomes use their own active payload contracts."""
from pathlib import Path
import unittest
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.model import SumType
from surface.compiler.shared import emit_shared

PACKET=Path(__file__).resolve().parents[1]/'concurrency/named-outcome-workers'

class NamedOutcomeWorkers(unittest.TestCase):
    def setUp(self):self.source=(PACKET/'source.vive').read_text()

    def test_pure_source_sum_retains_its_full_result_width(self):
        model=Checked(self.source)
        scope=model.functions['run'].body[-1]
        self.assertIsInstance(scope.value.foreground.type.root().name,SumType)
        for emit in (lambda:Emitter(model).program_export('run'),lambda:emit_shared(model,'run')):
            core,_=emit()
            workers=[s for s in core.splitlines() if s.startswith('private proc surface_task_')]
            self.assertEqual(len(workers),2)
            self.assertEqual([s.count('?:word') for s in workers],[4,4])

    def test_named_match_stays_exhaustive(self):
        source=self.source.replace('            Empty => { front_score = 0; }','')
        with self.assertRaises(Diagnostic) as caught:Checked(source)
        self.assertEqual(caught.exception.code,'S_MATCH')

    def test_same_shape_named_outcomes_are_not_implicitly_interchangeable(self):
        source=self.source.replace('sum Packet { Empty, Pair(Work,Bool), Triple(Work,Work,Work) }','sum Packet { Empty, Pair(Work,Bool), Triple(Work,Work,Work) }\nsum Other { OtherEmpty, OtherPair(Work,Bool), OtherTriple(Work,Work,Work) }')
        start,end=source.index('left('),source.index('right(')
        left=source[start:end].replace('->Packet','->Other').replace('return Empty','return OtherEmpty').replace('return Pair','return OtherPair').replace('return Triple','return OtherTriple')
        source=source[:start]+left+source[end:]
        source=source.replace('foreground := left(','foreground:Packet := left(')
        with self.assertRaises(Diagnostic) as caught:Checked(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_record_payload_does_not_become_a_scalar_worker_leaf(self):
        source=self.source.replace('sum Packet {','record Box { value:Work; }\nsum Packet {').replace('Pair(Work,Bool)','Pair(Box,Bool)').replace('Pair(Work(Small(value)),flag)','Pair(Box(Work(Small(value))),flag)')
        source=source.replace('front_score = value*2;','front_score = value.value*2;').replace('back_score = value;','back_score = value.value;')
        with self.assertRaises(Diagnostic) as caught:Checked(source)
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')

    def test_worker_actuals_still_require_scalar_capture_contracts(self):
        source=self.source.replace('left(value:Work,mode:Mode,flag:Bool)','left(value:Work,mode:Mode,flag:Bool,packet:Packet)').replace('    scope jobs {','    packet:Packet := Empty();\n    scope jobs {').replace('foreground := left(n,front,flag);','foreground := left(n,front,flag,packet);')
        with self.assertRaises(Diagnostic) as caught:Checked(source)
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')
        self.assertIn('scalar inputs',caught.exception.message)
