"""Source-defined copyable outcomes use their own active payload contracts."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export
from surface.tests.task_dispatch import worker_headers

PACKET=Path(__file__).resolve().parents[1]/'concurrency/named-outcome-workers'

class NamedOutcomeWorkers(unittest.TestCase):
    def setUp(self):self.source=(PACKET/'source.vive').read_text()

    def test_pure_source_sum_retains_its_full_result_width(self):
        model=check(self.source)
        for worker in ('left', 'right'):
            self.assertEqual(model.functions[worker]['result'], 'Packet')
        for calls in ('inline', 'shared'):
            core, _ = export(model, 'run', calls=calls)
            workers=worker_headers(core)
            self.assertEqual(len(workers),2)
            self.assertEqual([s.count('?:word') for s in workers],[4,4])

    def test_named_match_stays_exhaustive(self):
        source=self.source.replace('            Empty => { front_score = 0; }','')
        with self.assertRaises(Diagnostic) as caught:check(source)
        self.assertEqual(caught.exception.code,'S_MATCH')

    def test_same_shape_named_outcomes_are_not_implicitly_interchangeable(self):
        source=self.source.replace('sum Packet { Empty, Pair(Work,Bool), Triple(Work,Work,Work) }','sum Packet { Empty, Pair(Work,Bool), Triple(Work,Work,Work) }\nsum Other { OtherEmpty, OtherPair(Work,Bool), OtherTriple(Work,Work,Work) }')
        start,end=source.index('left('),source.index('right(')
        left=source[start:end].replace('->Packet','->Other').replace('return Empty','return OtherEmpty').replace('return Pair','return OtherPair').replace('return Triple','return OtherTriple')
        source=source[:start]+left+source[end:]
        source=source.replace('foreground := left(','foreground:Packet := left(')
        with self.assertRaises(Diagnostic) as caught:check(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_record_payload_uses_its_known_copyable_schema(self):
        source=self.source.replace('sum Packet {','record Box { value:Work; }\nsum Packet {').replace('Pair(Work,Bool)','Pair(Box,Bool)').replace('Pair(Work(Small(value)),flag)','Pair(Box(Work(Small(value))),flag)')
        source=source.replace('front_score = value*2;','front_score = value.value*2;').replace('back_score = value;','back_score = value.value;')
        model=check(source)
        self.assertEqual(model.observation['records']['Box'], [['value', 'Work']])

    def test_known_copyable_outcomes_can_be_named_task_captures(self):
        source=self.source.replace('left(value:Work,mode:Mode,flag:Bool)','left(value:Work,mode:Mode,flag:Bool,packet:Packet)').replace('    scope jobs {','    packet:Packet := Empty();\n    scope jobs {').replace('foreground := left(n,front,flag);','foreground := left(n,front,flag,packet);')
        core,_=export(check(source), 'run')
        self.assertIn('parallel ',core)
