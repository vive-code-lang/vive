"""Typed loop reports distinguish read and close errors, including both at once."""
import unittest

from surface.tests.fixtures.iteration_cleanup import OUTCOMES, SOURCE, replay, run


class IterationLocalOutcomes(unittest.TestCase):
    def test_ordinary_and_simultaneous_errors_publish_one_complete_report(self):
        replay(self, OUTCOMES, 'observe_report', 'vive_iteration_report_run')
        both = dict(open_error_at=4, read_error_at=1, close_error_at=1)
        self.assertEqual(run(SOURCE, 'run', [3, 0], script=both),
                         dict(status='ok', result=dict(tag='Err', payload=[6])))

    def test_nested_results_keep_the_value_selected_after_settlement(self):
        report = SOURCE.split('pub fn run')[0]
        for decl, ty, constructor, result in [
            ('pub record Meta value:Total', 'Meta', 'Meta', {'value': 6}),
            ('pub variant Inner = Item value:Total', 'Inner', 'Item', {'tag': 'Item', 'payload': [6]}),
        ]:
            source = report.replace('pub variant Report = Ok value:Total',
                                    f'{decl} derive copy forget\npub variant Report = Ok value:{ty}')
            source = source.replace('return Ok(total)', f'return Ok({constructor}(total))')
            with self.subTest(ty=ty):
                self.assertEqual(run(source, 'report', [3, 0]),
                                 dict(status='ok', result=dict(tag='Ok', payload=[result])))
        source = SOURCE.replace('Result<Total,Code>', 'Result<Meta,Code>').replace(
            'return Ok(value)', 'return Ok(Meta(value))')
        source += '\npub record Meta value:Total derive copy forget\n'
        self.assertEqual(run(source, 'run', [3, 0]),
                         dict(status='ok', result=dict(tag='Ok', payload=[{'value': 6}])))


if __name__ == '__main__':
    unittest.main()
