"""Acquire and settle a distinct reader on each selected iteration."""
from textwrap import indent
import unittest

from surface.tests.fixtures.iteration_cleanup import OWNERS, SOURCE, replay, run
from surface.tools.native_frontend import Diagnostic, request


def acquired(body):
    start = SOURCE.index('      on fail invoke')
    end = SOURCE.index('\n    else\n      return Open', start)
    return SOURCE[:start] + indent(body, '      ') + SOURCE[end:]


class IterationLocalOwners(unittest.TestCase):
    def test_back_edge_and_terminal_paths_with_distinct_readers(self):
        replay(self, OWNERS, 'observe_result', 'vive_iteration_run')

    def test_inner_reader_must_be_settled_once_on_each_path(self):
        close = 'invoke p.iteration_close(h,closed) either'
        for body, reason in [
            ('invoke p.iteration_read(h,data) either', "different ownership states for 'h'"),
            ('continue', "different ownership states for 'h'"),
            ('break', "'h' must be vacant"),
            ('return Ok(0)', "'h' must be vacant"),
            (close + '\ninvoke p.iteration_read(h,again) either', "'h' is not definitely live"),
        ]:
            with self.subTest(body=body), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=OWNERS / 'reader.vive', source=acquired(body))
        source = SOURCE.replace('      on fail invoke p.iteration_close(h,unused) either\n', '')
        with self.assertRaisesRegex(Diagnostic, "'h' must be vacant"):
            request('check', path=OWNERS / 'reader.vive', source=source)

    def test_second_owner_and_retained_parent_have_separate_duties(self):
        body = '''if try invoke p.iteration_open(i,second,extra)
  invoke p.iteration_close(second,done) either
invoke p.iteration_close(h,closed) either'''
        source = acquired(body).split('pub fn run')[0].replace(
            'pub fn report(limit:', 'fn report(edit parent:Reader, limit:')
        request('check', path=OWNERS / 'reader.vive', source=source)
        with self.assertRaisesRegex(Diagnostic, "input 'owner' requires edit"):
            request('check', path=OWNERS / 'reader.vive', source=source + '''
fn inspect(owner:Reader)
  invoke p.iteration_read(owner,data) either
''')

    def test_acquiring_helper_in_loop_condition_endpoint_and_body(self):
        source = SOURCE + '''
fn balanced(index:word):word
  if try invoke p.iteration_open(index,next,opened)
    invoke p.iteration_close(next,closed) either
    return 1
  return 0

pub fn acquire(limit:Count):word
  result:word := 0
  while balanced(0)? > 0
    for i in 0..word(limit)
      for j in 0..balanced(i)?
        result += balanced(j)?
    break
  return result
'''
        self.assertEqual(run(source, 'acquire', [3]), dict(status='ok', result=3))

    def test_stored_result_transfers_each_acquired_owner(self):
        source = SOURCE + '''
fn open(index:word):Result<Reader,Code>
  if try invoke p.iteration_open(index,h,opened)
    return Ok(move h)
  return Err(Code(opened))

pub fn stored(limit:Count):word
  result:word := 0
  for i in 0..word(limit)
    storage := open(i)?
    match storage
      Ok(owner) =>
        invoke p.iteration_close(owner,closed) either
        result += 1
      Err(code) => return word(code)
  return result
'''
        self.assertEqual(run(source, 'stored', [3]), dict(status='ok', result=3))


if __name__ == '__main__':
    unittest.main()
