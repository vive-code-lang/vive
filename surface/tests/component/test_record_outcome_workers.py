"""Record-bearing outcomes compose only known copyable Source value schemas."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export

PACKET=Path(__file__).resolve().parents[1]/'concurrency/record-outcome-workers'

class RecordOutcomeWorkers(unittest.TestCase):
    def setUp(self):self.source=(PACKET/'source.vive').read_text()

    def test_result_and_named_sum_keep_their_distinct_flat_widths(self):
        model = check(self.source)
        self.assertEqual(model.functions['left']['result_width'], 4)
        self.assertEqual(model.functions['right']['result_width'], 5)
        for strategy in ('inline', 'shared'):
            core, _ = export(model, 'run', calls=strategy)
            instructions = [line.split() for line in core.splitlines()]
            launch, = (words for words in instructions if words and words[0] == 'parallel')
            workers = {launch[1], launch[launch.index('|') + 1]}
            headers = [words[words.index('proc'):] for words in instructions if 'proc' in words]
            widths = [sum(arg.endswith('?:word') for arg in header[:header.index('ok')])
                      for header in headers if header[1] in workers]
            self.assertEqual(sorted(widths), [4, 5])

    def test_equal_leaf_layout_does_not_erase_record_payload_identity(self):
        source=self.source.replace('record Frame { point:Point; mark:Work; }','record Frame { point:Point; mark:Work; }\nrecord Other { point:Point; mark:Work; }')
        source=source.replace('reply:Result[Frame,Code] := Ok(built);','reply:Result[Other,Code] := Ok(built);')
        with self.assertRaises(Diagnostic) as caught:check(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_nested_record_payload_match_still_requires_every_alternative(self):
        source=self.source.replace('                    Empty => { return Ok(first+checked); }','')
        with self.assertRaises(Diagnostic) as caught:check(source)
        self.assertEqual(caught.exception.code,'S_MATCH')

    def test_error_contract_cannot_be_reinterpreted_as_parent_launch_error(self):
        source=self.source.replace('        checked:Total := Total(Small(guard));','        ready := foreground?;\n        checked:Total := Total(Small(guard));')
        with self.assertRaises(Diagnostic) as caught:check(source)
        self.assertEqual(caught.exception.code,'S_TYPE')
