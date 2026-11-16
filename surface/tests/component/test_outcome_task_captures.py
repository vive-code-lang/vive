"""Copyable outcomes retain complete snapshots and exact payload identities."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export
from surface.tests.task_dispatch import dispatch_arms

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/outcome-captures'


class OutcomeTaskCaptures(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET / 'source.vive').read_text()

    def test_named_sum_and_result_get_complete_distinct_capture_words(self):
        model = check(self.source)
        left = model.functions['left']
        self.assertEqual(left['parameter_widths'][:2], [4, 2])
        for calls in ('inline', 'shared'):
            core, _ = export(model, 'run', calls=calls)
            arms = dispatch_arms(core)
            self.assertEqual([len(arm)-1 for arm in arms], [8, 8])
            self.assertEqual(len({slot for arm in arms for slot in arm[1:]}), 16)

    def test_frozen_non_name_and_prelaunch_control_refusals(self):
        for case in json.loads((PACKET / 'CASES.json').read_text())['static_controls']:
            # Preserved historical packet; matching is deliberately promoted by
            # test_task_prelude_matching and test_task_setup_completion; constructor
            # actuals remain refused.
            if case['id'] in ('prelude-matching-remains-excluded', 'prelude-propagation-remains-excluded'):
                continue
            source = self.source.replace(case['old'], case['new']) + case.get('append', '')
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic):
                check(source)

    def test_equal_error_ranges_do_not_replace_the_result_nominal(self):
        source = self.source.replace('domain Code = 0..1;',
            'domain Code = 0..1;\ndomain OtherCode = 0..1;')
        source = source.replace('left(packet:Packet,reply:Result[Work,Code]',
            'left(packet:Packet,reply:Result[Work,OtherCode]')
        with self.assertRaises(Diagnostic) as caught:
            check(source)
        self.assertEqual(caught.exception.code, 'S_TYPE')

    def test_view_mode_does_not_turn_an_outcome_into_a_loan(self):
        with self.assertRaises(Diagnostic):
            check(self.source.replace('left(packet:Packet,', 'left(view packet:Packet,'))

    def test_transitive_source_copy_helpers_keep_known_outcome_schemas(self):
        source = self.source.replace('saved_packet := packet;', 'saved_packet := copy_packet(packet);')
        source = source.replace('saved_reply := reply;', 'saved_reply := copy_reply(reply);')
        source += '\ncopy_packet(value:Packet)->Packet { return value; }'
        source += '\ncopy_reply(value:Result[Work,Code])->Result[Work,Code] { return value; }'
        self.assertIn('parallel ', export(check(source), 'run', calls='shared')[0])
