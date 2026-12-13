"""Only the chosen arm's fields belong to a typed result."""
import json
from pathlib import Path
import unittest

from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).parents[1] / 'records/native-outcomes'


class NativeRecordOutcomes(unittest.TestCase):
    def test_public_typed_producers_preserve_the_active_fields(self):
        for row in json.loads((HERE / 'CASES.json').read_text())['cases']:
            with self.subTest(case=row['id']):
                observed = request('run', path=HERE / 'replies.vive', entry=row['entry'],
                                   inputs=row['semantic_inputs'])['observation']
                expected = row['expected']
                if expected['status'] == 'trap':
                    self.assertEqual(observed, {'status': 'err', 'result': None})
                else:
                    reply = expected['logical']
                    value = {'tag': reply['tag'], 'payload': reply['payloads']}
                    self.assertEqual(observed, {'status': 'ok', 'result': value})

    def test_private_producer_is_not_a_host_entry(self):
        with self.assertRaises(Diagnostic) as error:
            request('run', path=HERE / 'replies.vive', entry='reply', inputs=[-4, 0, True, True])
        self.assertEqual(error.exception.code, 'S_VISIBILITY')

    def test_sibling_after_an_empty_or_populated_case(self):
        source = '''pub record Pair delta:i8 ready:bool derive copy forget
pub variant Reply = Empty | Value pair:Pair derive copy forget
pub record State reply:Reply count:i8 derive copy forget
pub fn sample(ready:bool):State
  if ready return State(Reply.Value(Pair(-2, true)), 19)
  return State(Reply.Empty(), 19)
'''
        for ready, reply in [(True, {'tag': 'Value', 'payload': [{'delta': -2, 'ready': True}]}),
                             (False, {'tag': 'Empty', 'payload': []})]:
            observed = request('run', path='nested.vive', source=source, entry='sample', inputs=[ready])
            self.assertEqual(observed['observation'], {'status': 'ok', 'result': dict(reply=reply, count=19)})
