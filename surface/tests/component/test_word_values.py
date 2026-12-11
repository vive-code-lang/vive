"""Source admission for the independently frozen direct Words value contract."""
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from surface.tests.native import Diagnostic, export, load

HERE = Path(__file__).resolve().parents[1] / 'libraries/word-spans/values'


class WordValues(unittest.TestCase):
    def checked(self, source=None, profile='readonly-bytes'):
        text = source if source is not None else (HERE / 'source.vive').read_text()
        with patch('subprocess.run', side_effect=AssertionError('Source-only process')):
            return load(HERE / 'source.vive', source=text, source_profile=profile)

    def source(self, expression, *, position='index:Index', root='view input:Words'):
        return (f'module values; pub domain Index=0..18446744073709551615; '
                f'pub domain Value=0..255; pub run({root},{position})->Value '
                f'{{return {expression};}}')

    def refuses(self, source, code):
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source)
        self.assertEqual(caught.exception.code, code)

    def test_frozen_literal_answers_include_word_width_and_child_origins(self):
        cases = json.loads((HERE / 'CASES.json').read_text())['normal']
        self.assertEqual(len(cases), 24)
        self.assertEqual([row['expected']['words'] for row in cases[:6]],
                         [[7], [], [], [255], [], [9]])
        self.assertEqual(cases[7]['expected']['words'], [2**64 - 1])
        self.assertEqual(cases[21]['expected']['words'], [3])
        self.assertTrue(all(row['final_backing'] == row['backing'] for row in cases))

    def test_provider_free_admission_preserves_explicit_domains_and_view(self):
        checked = self.checked()
        self.assertEqual(checked.observation['providers'], {})
        self.assertEqual(checked.api('small')['profile'], 'scalar-0-readonly-words')
        self.assertEqual(checked.functions['wide']['result'], 'Word')
        self.assertEqual(checked.functions['small']['access'], {'input': 'view'})
        self.assertEqual(checked.observation['domains']['Word'], [0, str(2**64 - 1)])

    def test_checked_reads_take_argument_and_arithmetic_domains(self):
        for operand in ('input[index]', 'input.len'):
            source = self.source(f'bounded({operand})')
            source += ' bounded(value:Value)->Value { return value; }'
            direct = self.checked(source)
            explicit = self.checked(source.replace(f'bounded({operand})', f'bounded(Value({operand}))'))
            self.assertEqual(export(direct, 'run')[0], export(explicit, 'run')[0])
        for read in ('input[index]', 'input.len'):
            direct = self.checked(self.source(f'{read} & 1'))
            explicit = self.checked(self.source(f'Value({read}) & 1'))
            self.assertEqual(export(direct, 'run')[0], export(explicit, 'run')[0])
        self.refuses(self.source('Value(input.length)'), 'S_TYPE')
        self.refuses(self.source('Value(input[index][0])'), 'S_UNSUPPORTED')

    def test_extent_comparison_and_selected_byte_have_independent_domains(self):
        source = self.source('input[index]', root='view input:Bytes').replace(
            'return input[index];', 'if index < input.len { return input[index]; } return 0;')
        explicit = source.replace('input.len', 'Index(input.len)').replace('input[index]', 'Value(input[index])')
        self.assertEqual(export(self.checked(source), 'run')[0], export(self.checked(explicit), 'run')[0])
        self.refuses(source.replace('index < input.len', 'input[index] == 0'), 'S_INFERENCE')

    def test_index_has_independent_numeric_contract(self):
        self.refuses(self.source('Value(input[index])', position='index:Bool'), 'S_TYPE')
        self.refuses(self.source('Value(input[0+1])'), 'S_INFERENCE')
        self.refuses(self.source('Value(input[18446744073709551616])'), 'S_CONSTANT')
        self.refuses(self.source('Value(input[-1])'), 'S_UNSUPPORTED')

    def test_only_builtin_words_view_authorizes_projection(self):
        # The exact old Bytes actor is separately admitted by #378; its
        # numerical Words controls and prior receipts are unchanged.
        program = self.checked(self.source('Value(input[index])', root='view input:Bytes'))
        self.assertEqual(program.api('run')['profile'], 'scalar-0-readonly-bytes')
        self.refuses(self.source('Value(input[index])', root='input:Index'), 'S_UNSUPPORTED')
        self.refuses(self.source('Value(input[index])').replace('pub domain Value=',
                     'pub domain Words=0..10; pub domain Value='), 'S_RESOURCE')
        self.refuses(self.source('Value(input[index])', root='edit input:Words'), 'S_VIEW')

    def test_projection_does_not_make_a_storable_or_returned_view(self):
        self.refuses(self.source('Value(input[index])').replace(
            'return Value(input[index]);', 'copy:=input; return Value(input[index]);'), 'S_VIEW')
        source = self.source('copy').replace('return copy;', 'copy:=input[index]; return copy;')
        direct = self.checked(source)
        explicit = self.checked(source.replace('input[index]', 'Value(input[index])'))
        self.assertEqual(export(direct, 'run')[0], export(explicit, 'run')[0])
        self.refuses(source.replace('return copy;', 'return 0;'), 'S_INFERENCE')

    def test_scalar_and_record_len_names_still_have_ordinary_meaning(self):
        source = ('module scalar; pub domain Value=0..255; '
                  'record Pair {len:Value;} '
                  'pub run(index:Value)->Value {p:=Pair(index); return Value(p.len);}')
        self.assertEqual(self.checked(source).api('run')['profile'], 'scalar-0')


if __name__ == '__main__':
    unittest.main()
