"""A helper borrows a child window and can return an ordinary copyable value."""
import unittest

from surface.tests.word_windows import cases, replay
from surface.tools.native_frontend import request


class WordSpanHelperWindows(unittest.TestCase):
    def test_nested_origins_parent_reuse_and_wide_copy(self):
        rows = cases('helpers')
        adopted, unlinked, whole = rows['controls']
        replay(self, 'helpers/window.vive', rows['normal'] + [whole])
        replay(self, 'helpers/unlinked.vive', [dict(adopted, entry='historical'), unlinked])

    def test_repeated_windows_do_not_overwrite_previous_ones(self):
        source = '''fn read(xs:span, i:word):word => xs[i]
pub fn pair(xs:span):word
  low := xs[..2]?
  high := xs[1..]?
  return read(low, 0)? * 100 + read(high, 0)? * 10 + read(low, 1)?
'''
        row = request('run', path='<source>', source=source, entry='pair', inputs=['span:2,4,8'])
        self.assertEqual(row['observation'], {'status': 'ok', 'result': 244})

    def test_many_workers_keep_their_own_borrow_and_call_target(self):
        lines = [f'fn w{i}(xs:span):word => xs[0] * {i}' for i in range(128)]
        for group in range(16):
            first = group * 8
            calls = [f'w{i}(xs[{i}..{i + 1}])?' for i in range(first, first + 8)]
            lines.append(f'fn g{group}(xs:span):word => ' + ' + '.join(calls))
        lines.append('pub fn run(xs:span):word => ' + ' + '.join(f'g{i}(xs)?' for i in range(16)))
        data = 'span:' + ','.join(str(i) for i in range(128))
        row = request('run', path='<source>', entry='run', source='\n'.join(lines), inputs=[data])
        self.assertEqual(row['observation'], {'status': 'ok', 'result': 690880})
