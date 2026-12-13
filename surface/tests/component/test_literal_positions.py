"""Replay the frozen byte-window coordinates and outcomes with typed callers."""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
CORPUS = ROOT / 'surface/tests/libraries/borrowed-bytes/syntax/literal-positions.json'
CASES = {row['id']: row for row in json.loads(CORPUS.read_text())['cases']}


def program(case):
    text = case['source']
    window = re.search(r'input\[.*?\]', text)[0].replace('[-1..', '[-word(1)..')
    args = ', '.join(f"{name}:{'Low' if name + ':Low' in text else 'N'}" for name in ('first', 'last'))
    return f"""pub domain N = 0..=9
pub domain Low = 2..=9
pub variant Reply = Err value:N | Ok value:N derive copy forget
fn probe(last:N, input:bytes, first:N):Reply
  size := N(input.len)?
  if first == 0
    return Reply.Err(size)
  return Reply.Ok(size)
pub fn run(input:bytes, {args}, mode:N):Reply => probe(1,{window},mode)?
pub fn ignore(input:bytes, {args}, mode:N):bool
  ignored := probe(1,{window},mode)?
  return true
"""


class LiteralPositions(unittest.TestCase):
    def setUp(self):
        self.path = Path(self.enterContext(tempfile.TemporaryDirectory())) / 'positions.vive'

    def replay(self, entry, raw, args, result, *, invalid=False):
        reply = subprocess.run([ROOT / 'vive', 'run', self.path, '--entry', entry,
                                '--inputs', 'hex:' + raw, *map(str, args)], capture_output=True)
        if invalid:
            self.assertIsNone(result)
            self.assertEqual(reply.returncode, 2)
            self.assertEqual(json.loads(reply.stderr)['diagnostic']['code'], 'S_INPUT')
            return
        self.assertEqual(reply.returncode, 0, reply.stderr)
        self.assertEqual(json.loads(reply.stdout), dict(status='err' if result is None else 'ok', result=result))

    def test_typed_coordinates_and_outcomes(self):
        for key, case in CASES.items():
            for obs in case['observations']:
                with self.subTest(case=key, observation=obs['id']):
                    self.path.write_text(program(case))
                    words = obs['words']
                    result = None
                    if obs['ok']:
                        result = (bool(words[0]) if obs['entry'] == 'ignore' else
                                  dict(tag=['Err', 'Ok'][words[0]], payload=words[1:]))
                    self.replay(obs['entry'], obs['hex'], obs['inputs'], result,
                                invalid=obs['id'] == 'bad-entry-domain')

    def test_word_overflow_and_explicit_domain_bounds(self):
        sources = [(program(CASES[key]), 'does not fit in a word') for key in ('word-overflow', 'word-overflow-hex')]
        sources += [(program(CASES['explicit-conversion-still-invalid']), 'outside range'),
                    ('domain N = 0..=9\npub fn run():N => 4294967296\n', 'outside range')]
        for text, reason in sources:
            self.path.write_text(text)
            result = subprocess.run([ROOT / 'vive', 'check', self.path], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(reason, result.stderr)

    def test_completed_coordinates_are_independent(self):
        lengths = {'constant-expression-unresolved': 0, 'constant-expression-not-Low': 1,
                   'bool-position': 2, 'negative-position': None, 'literal-budget-exceeded': 0}
        for key, length in lengths.items():
            with self.subTest(case=key):
                self.path.write_text(program(CASES[key]))
                self.replay('run', '102030', [2, 2, 1],
                            None if length is None else dict(tag='Ok', payload=[length]))

    def test_unused_local_and_forwarded_windows_still_check_bounds(self):
        self.path.write_text("""fn helper(input:bytes):bool => true
pub fn saved(input:bytes):bool
  length := 1
  window := input[0..length]
  return true
pub fn forwarded(input:bytes):bool => helper(input[0..1])?
""")
        for entry in ('saved', 'forwarded'):
            self.replay(entry, '00', [], True)
            self.replay(entry, '', [], None)
