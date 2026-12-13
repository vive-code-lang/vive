"""Replay nested byte loans, guarded payloads and ordered argument effects."""
import json
from pathlib import Path
import re
import unittest

from surface.tests.native import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / 'libraries/borrowed-bytes/helpers'
WINDOWS = HERE / 'windows.vive'
ORDER = json.loads((HERE / 'ordering.json').read_text())
CASES = (json.loads((HERE / 'cases.json').read_text())['cases'] + ORDER['cases']
         + json.loads((HERE / 'additions.json').read_text())['cases'])

# Keep the pure Core stamp and probe. An extra mutable view exposes the
# argument evaluation trace, even if a later bound or payload is refused.
TRACE = ORDER['reference_provider'].removeprefix('private ') + """
pub domain N = 0..=9
domain Small = 0..=1
pub variant Reply = Err error:N | Ok value:N derive copy forget
fn note(edit trace:mutbytes, value:word)
  for i in ..trace.len
    if trace[i] == 255
      trace[i] = value
      return
  fail
fn step(edit trace:mutbytes, value:N):N
  note(edit trace, word(value)?)?
  invoke stamp(word(value)?, out) either
  return N(out)?
fn via(last:N, input:bytes, first:N, edit trace:mutbytes):Reply
  note(edit trace, 9)?
  if try invoke probe(word(last)?, input, word(first)?, out)
    return Ok(N(out)?)
  return Err(N(out)?)
"""


def traced(case):
    if case['id'] == 'ignored-error-payload':
        return TRACE + """pub fn run(input:bytes, mode:N, edit trace:mutbytes):bool
  match via(1, input[0..3], mode, edit trace)?
    Err(code) =>
      checked := Small(code)?
      return true
    Ok(n) => return true
"""
    arguments = case['source'].rsplit('return via(', 1)[1].split(');', 1)[0]
    prior, window, later = [re.sub(r'step\((\w+)\)', r'step(edit trace, \1)?', arg)
                            for arg in arguments.split(',')]
    guard = '  if mode == 0 return Err(0)\n' if case['id'] == 'nonexecuted-branch' else ''
    # The historical calls validated the window before the final argument.
    # Bind the loan explicitly to retain that order on a short root.
    return (TRACE + 'pub fn run(input:bytes, first last mode:N, edit trace:mutbytes):Reply\n'
            + guard + f'  prior := {prior}\n  part := {window}\n'
            + f'  return via(prior, part, {later}, edit trace)?\n')


class HelperWindows(unittest.TestCase):
    def test_original_results_and_effect_order(self):
        for case in CASES:
            for row in case['observations']:
                with self.subTest(case=case['id'], observation=row['id']):
                    inputs = ['hex:' + row['hex'], *row['inputs']]
                    fields = dict(path=str(WINDOWS), entry=case['id'].replace('-', '_'))
                    if 'trace' in row:
                        fields = dict(path='trace.vive', source=traced(case), entry='run')
                        inputs.append('hex:ffffffffffff')
                    if row['id'] in ('entry-domain', 'unused-entry-domain'):
                        self.assertFalse(row['ok'])
                        with self.assertRaises(Diagnostic) as error:
                            request('run', inputs=inputs, **fields)
                        self.assertEqual(error.exception.code, 'S_INPUT')
                        continue
                    actual = request('run', inputs=inputs, **fields)['observation']
                    if 'trace' in row:
                        observed, = actual.pop('mutableBytes')
                        self.assertEqual(observed, row['trace'] + [255] * (6 - len(row['trace'])))
                    value = None
                    if row['ok']:
                        words = row['words']
                        if len(words) == 1:
                            value = bool(words[0])
                        else:
                            tag, n = words
                            value = dict(tag=['Err', 'Ok'][tag], payload=[n] if tag or 'trace' in row else [])
                    self.assertEqual(actual, dict(status='ok' if row['ok'] else 'err', result=value))

    def test_custom_export_cannot_replace_an_imported_worker(self):
        fields = dict(path=str(WINDOWS), entry='literal_window')
        result = request('emit-core-export', **fields, exportName='window_entry')
        self.assertEqual(result['core_entry'], 'window_entry')
        with self.assertRaisesRegex(Diagnostic, 'already in the module or its public imports'):
            request('emit-core-export', **fields, exportName='read_first')

    def test_domain_named_bytes_is_not_a_borrowed_view(self):
        source = 'pub domain Bytes = 0..=9\npub fn run(n:Bytes):Bytes => n\n'
        value = request('run', path='identity.vive', source=source, entry='run', inputs=[8])
        self.assertEqual(value['observation'], dict(status='ok', result=8))
