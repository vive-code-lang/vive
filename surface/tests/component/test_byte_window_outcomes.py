"""Window preflight and ordinary provider refusal have different payloads."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export, request

HERE = Path(__file__).resolve().parents[1] / 'libraries/borrowed-bytes/window-outcomes'

# Append the original private Core provider, including its destructive input edits.
CLIENT = """
pub domain N = 0..=9
pub variant Answer = Err size:N | Ok size first last:N derive copy forget

fn observe(last:N, input:bytes, first:N):Answer
  lo, hi := word(first), word(last)
  if try invoke probe(input, lo, hi, value)
    return Ok(N(value)?, first, last)
  return Err(N(value)?)

pub fn run(input:bytes, first last:N):Answer
  return observe(last, input[first..last], first)?

pub fn ignore(input:bytes, first last:N):bool
  _ := run(..)?
  return true

pub fn repeated(input:bytes, first last:N):Answer
  _ := run(..)?
  return observe(..)?
"""


def emit(entry, provider='provider.vive', name=None):
    program = check(CLIENT + (HERE / provider).read_text())
    return export(program, entry, export_name=name)


def observe(text, entry, row):
    return request('run', source=text, path='<source>', entry=entry,
                   inputs=['hex:' + row['hex'], *row['inputs']])['observation']


class ByteWindowOutcomes(unittest.TestCase):
    def test_err_carries_a_checked_size_only_after_window_admission(self):
        rows = json.loads((HERE / 'cases.json').read_text())['cases']
        for entry in ('run', 'ignore'):
            text, mappings = emit(entry)
            self.assertTrue(mappings)
            self.assertTrue(all(1 <= m['core_line'] <= len(text.splitlines()) for m in mappings))
            for row in rows:
                with self.subTest(entry=entry, case=row['id']):
                    if row['id'].startswith('bad-domain-'):
                        with self.assertRaises(Diagnostic) as err:
                            observe(text, entry, row)
                        self.assertEqual(err.exception.code, 'S_INPUT')
                        continue
                    actual = observe(text, entry, row)
                    if not row['ok']:
                        self.assertEqual(actual, {'status': 'err', 'result': None})
                        continue
                    tag, *payload = row['words']
                    value = {'tag': ['Err', 'Ok'][tag], 'payload': payload if tag else payload[:1]}
                    self.assertEqual(actual, {'status': 'ok', 'result': value if entry == 'run' else True})

    def test_invalid_provider_payload_refuses_even_when_discarded(self):
        for entry in ('run', 'ignore'):
            text, _ = emit(entry, 'invalid-payload.vive')
            for first in (0, 1):
                with self.subTest(entry=entry, first=first):
                    actual = observe(text, entry, {'hex': '01020304', 'inputs': [first, 3]})
                    self.assertEqual(actual, {'status': 'err', 'result': None})

    def test_repeated_call_observes_the_whole_parent_and_original_inputs(self):
        name = 'surface_byte_outcome_2'
        text, _ = emit('repeated', name=name)
        actual = observe(text, name, {'hex': '01020304', 'inputs': [1, 3]})
        self.assertEqual(actual, {'status': 'ok', 'result': {'tag': 'Ok', 'payload': [4, 1, 3]}})


if __name__ == '__main__':
    unittest.main()
