"""Source admission for the independently frozen direct Words value contract."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Diagnostic
from surface.compiler.modules import load
from surface.compiler.profiles import SourceProfile

HERE = Path(__file__).resolve().parents[1] / 'libraries/word-spans/values'


class WordValues(unittest.TestCase):
    def checked(self, source=None, profile=SourceProfile.READONLY_BYTES):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'source.vive'
            path.write_text(source if source is not None else (HERE / 'source.vive').read_text())
            with patch('subprocess.run', side_effect=AssertionError('Source-only process')):
                return load(path, None, source_profile=profile)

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
        self.assertEqual(checked.externals, {})
        self.assertTrue(checked.has_word_spans)
        self.assertEqual(checked.functions['wide'].result, 'Word')
        self.assertEqual(checked.functions['small'].modes, {'input': 'view'})
        self.assertEqual(checked.domains['Word'], (0, 2**64 - 1))

    def test_raw_projection_and_unknown_member_refuse(self):
        self.refuses(self.source('input[index]'), 'S_UNSUPPORTED')
        self.refuses(self.source('input.len'), 'S_VIEW')
        self.refuses(self.source('Value(input.length)'), 'S_TYPE')
        self.refuses(self.source('Value(input[index][0])'), 'S_UNSUPPORTED')

    def test_index_has_independent_numeric_contract(self):
        self.refuses(self.source('Value(input[index])', position='index:Bool'), 'S_TYPE')
        self.refuses(self.source('Value(input[0+1])'), 'S_INFERENCE')
        self.refuses(self.source('Value(input[18446744073709551616])'), 'S_CONSTANT')
        self.refuses(self.source('Value(input[-1])'), 'S_UNSUPPORTED')

    def test_only_builtin_words_view_authorizes_projection(self):
        # The exact old Bytes actor is separately admitted by #378; its
        # numerical Words controls and prior receipts are unchanged.
        self.assertFalse(self.checked(self.source('Value(input[index])', root='view input:Bytes')).has_word_spans)
        self.refuses(self.source('Value(input[index])', root='input:Index'), 'S_UNSUPPORTED')
        self.refuses(self.source('Value(input[index])').replace('pub domain Value=',
                     'pub domain Words=0..10; pub domain Value='), 'S_RESOURCE')
        self.refuses(self.source('Value(input[index])', root='edit input:Words'), 'S_VIEW')

    def test_projection_does_not_make_a_storable_or_returned_view(self):
        self.refuses(self.source('Value(input[index])').replace(
            'return Value(input[index]);', 'copy:=input; return Value(input[index]);'), 'S_VIEW')
        self.refuses(self.source('Value(input[index])').replace(
            'return Value(input[index]);', 'copy:=input[index]; return Value(copy);'), 'S_UNSUPPORTED')

    def test_scalar_and_record_len_names_still_have_ordinary_meaning(self):
        source = ('module scalar; pub domain Value=0..255; '
                  'record Pair {len:Value;} '
                  'pub run(index:Value)->Value {p:=Pair(index); return Value(p.len);}')
        self.assertFalse(self.checked(source).has_word_spans)


if __name__ == '__main__':
    unittest.main()
