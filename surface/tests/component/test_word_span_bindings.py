"""Read checked word windows through the original providers and result domains."""
import json
from pathlib import Path
import unittest

from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / 'libraries/word-spans'
SOURCE = HERE / 'borrowed.vive'


class WordSpanBindings(unittest.TestCase):
    def test_selected_window_does_not_narrow_unread_words(self):
        rows = json.loads((HERE / 'behavior.json').read_text())['cases']
        for row in rows:
            entry = row['procedure']
            if row.get('caller') == 'ignore':
                entry = 'ignore_error' if entry == 'report_error' else 'ignore_byte'
            elif entry == 'read_at' and row['result_domain'][1] == 255:
                entry = 'byte_at'
            elif entry == 'count_words' and row['result_domain'][1] == 1:
                entry = 'tiny_count'
            # Pass the entire backing array. The Vive caller opens the subspan.
            words = 'span:' + ','.join(map(str, row['backing']))
            inputs = [words, row['begin'], row['end'], *(row['inputs'] or [0])]
            args = dict(path=SOURCE, entry=entry, inputs=encode(inputs))
            outcome = row['source']['outcome']
            with self.subTest(row=row['id']):
                if outcome == 'entry-domain-trap':
                    with self.assertRaises(Diagnostic) as error:
                        request('run', **args)
                    self.assertEqual(error.exception.code, 'S_INPUT')
                    continue
                report = request('run', **args)['observation']
                payload = row['source']['payload']
                if outcome == 'fault':
                    expected = {'status': 'trap'}
                elif outcome == 'result-domain-trap':
                    expected = {'status': 'err', 'result': None}
                elif row.get('caller') == 'ignore':
                    expected = {'status': 'ok', 'result': payload[0]}
                else:
                    expected = {'status': 'ok', 'result': {'tag': outcome.title(), 'payload': payload}}
                self.assertEqual(report, expected)

    def test_physical_element_kind_is_preserved(self):
        for kind, other in [('bytes', 'span'), ('span', 'bytes')]:
            source = f"""proc first in input:{kind} value?:word ok = value err =
  {kind}.load value input 0 ?
  return ok
end
pub fn read(input:{other}):word => first(input)?
"""
            with self.subTest(kind=kind), self.assertRaisesRegex(Diagnostic, f'expected {kind}'):
                request('check', path='<source>', source=source)
