"""Checked owner exits backed by the independent file policy histories."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.fixtures.word_observers import check_words
from surface.tests.resources.owned.observe import HERE, PROGRAM, modeled
from surface.tools.native_frontend import Diagnostic, request


def check(source):
    request('check', path=HERE / 'policy.vive', source=source)


def while_live(statement):
    return PROGRAM.replace('  if mapping return', f'  {statement}\n  if mapping return')


class Owned(unittest.TestCase):
    def test_refusals_and_cleanup_reports(self):
        with tempfile.TemporaryDirectory() as directory:
            for path, rows in modeled(Path(directory)):
                check_words(path, rows)

    def test_a_branch_may_close_a_second_owner_or_keep_the_first_in_a_loop(self):
        check(while_live('''if try invoke host.open_resource(extra, extra_code)
    invoke host.finish_resource(extra, done) either
  more := mapping
  while more
    more = false'''))

    def test_neither_exit_can_drop_or_duplicate_an_owner(self):
        for statement, reason in [
            ('if mapping return Ok(value)', 'must be vacant'),
            ('narrowed := small(value)?', 'must be vacant'),
            ('other := owner', 'does not permit copying'),
            ('owner = 0', 'found ExitResource'),
            ('raw := owner.handle', 'private to its module'),
            ('invoke host.finish_resource(owner, first) either', 'not definitely live'),
            ('invoke host.open_resource(extra, extra_code) either', 'vacant on another'),
        ]:
            with self.subTest(statement=statement), self.assertRaisesRegex(Diagnostic, reason):
                check(while_live(statement))

    def test_short_circuit_cannot_hide_consumption(self):
        program = while_live('closed := mapping && consume(move owner)?') + '''
fn consume(take owner:ExitResource):bool
  invoke host.finish_resource(owner, ignored) either
  return true
'''
        with self.assertRaisesRegex(Diagnostic, 'vacant on another'):
            check(program)

    def test_retained_and_consumed_owners_are_distinct(self):
        for old, new, reason in [
            ('host.read_resource(owner, reply)', 'host.finish_resource(owner, reply)',
             'not definitely live'),
            ('host.finish_resource(owner, result)', 'host.read_resource(owner, result)',
             'must be vacant'),
            ('owner: move owner', 'owner: owner', "Pass 'move owner'"),
            ('read(edit owner)?', 'read(move owner)?', "Pass 'edit owner'"),
            ('host.finish_resource(owner, ignored)', 'host.read_resource(owner, ignored)',
             "'owner' must be vacant"),
        ]:
            with self.subTest(new=new), self.assertRaisesRegex(Diagnostic, reason):
                check(PROGRAM.replace(old, new))


if __name__ == '__main__':
    unittest.main()
