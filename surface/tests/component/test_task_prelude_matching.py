"""Pure setup matching selects snapshots; launch authority stays unchanged."""
import json
from pathlib import Path
import unittest

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/outcome-captures'


class TaskPreludeMatching(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET/'source.vive').read_text()
        selectors = json.loads((PACKET/'CASES.json').read_text())['static_controls']
        self.selector = next(x for x in selectors if x['id']=='prelude-matching-remains-excluded')
        self.matched = self.source.replace(self.selector['old'], self.selector['new'])

    def test_historical_match_selector_is_deliberately_promoted(self):
        model = Checked(self.matched)
        for emit in (lambda: Emitter(model).program_export('run'),
                     lambda: emit_shared(model,'run')):
            core, _ = emit()
            self.assertEqual(sum(x.strip().startswith('parallel ') for x in core.splitlines()),1)

    def test_independent_result_record_and_named_sum_setup_composes(self):
        source = (PACKET.parent/'prelude-matching/source.vive').read_text()
        model = Checked(source)
        for emit in (lambda: Emitter(model).program_export('run'),
                     lambda: emit_shared(model,'run')):
            core, _ = emit()
            self.assertEqual(sum(x.strip().startswith('parallel ') for x in core.splitlines()),1)
            self.assertEqual(model.api('run')['functions']['run']['effects'],['spawn'])

    def test_match_arm_values_cannot_escape_into_task_actuals(self):
        source = self.matched.replace('foreground := left(packet,reply,n);',
                                      'foreground := left(packet,reply,value);')
        with self.assertRaises(Diagnostic) as caught:
            Checked(source)
        self.assertEqual(caught.exception.code,'S_NAME')

    def test_nonexhaustive_setup_match_is_rejected(self):
        source = self.matched.replace(' Err(code) => { inspected = Work(code); }','')
        with self.assertRaises(Diagnostic) as caught:
            Checked(source)
        self.assertEqual(caught.exception.code,'S_MATCH')

    def test_prelude_propagation_remains_rejected_inside_match(self):
        source = self.matched.replace('inspected = value;', 'ready := prepare(value)?; inspected = ready;')
        source += '\nprepare(x:Work)->Result[Work,Launch] { return Ok(x); }\n'
        with self.assertRaises(Diagnostic) as caught:
            Checked(source)
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')

    def test_match_arm_cannot_return_before_launch(self):
        source = self.matched.replace('inspected = value;', 'return Ok(Value(value));')
        with self.assertRaises(Diagnostic) as caught:
            Checked(source)
        self.assertEqual(caught.exception.code,'S_SCOPE')

    def test_prelude_match_helpers_remain_transitively_pure(self):
        source = self.matched.replace('match reply { Ok(value)', 'match probe(reply) { Ok(value)',1)
        source += '\nprobe(x:Result[Work,Code])->Result[Work,Code] !{spawn} { return x; }\n'
        with self.assertRaises(Diagnostic) as caught:
            Checked(source)
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')
