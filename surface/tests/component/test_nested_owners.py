"""Nested acquisition, branch joins and transitions with private file owners."""
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.native import Diagnostic, request
from surface.tests.resources.nested import replay


class NestedOwners(unittest.TestCase):
    def test_refusal_before_and_after_settling_both_owners(self):
        for name in ('joins.vive', 'transitions/program.vive'):
            with self.subTest(client=name), tempfile.TemporaryDirectory() as tmp:
                client, provider, cases = replay.stage(Path(tmp), name)
                replay.scripted(client, provider, cases)

    def test_an_owner_cannot_survive_on_only_one_branch(self):
        path = replay.HERE / 'program.vive'
        original = path.read_text()
        for before, after, reason in [
            ('outer := finish(move first)?', 'outer := finish(move second)?', 'live'),
            ('outer := finish(move first)?', 'outer := finish(move first)?\n      extra := read(edit first)?', 'live'),
            ('second := Lease(move raw_second)', 'second := Lease(move raw_second)\n      copy := first', 'copy'),
            ('edit first:Lease', 'first:Lease', 'read-only'),
            ('work inner = both(edit first, move second, 0, value)?', 'return Clean(0)', 'vacant'),
        ]:
            with self.subTest(after=after), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=path, source=original.replace(before, after))

    def test_selected_payloads_can_hold_more_owners_than_the_caller(self):
        direct = (replay.HERE / 'choice.vive').read_text()
        saved = direct.replace('match acquire(full)?', 'choice := acquire(full)?\n  match choice')
        calls = [Call('run', (False,), 7, owners=2), Call('run', (True,), 14, owners=3),
                 Call('run', (True,), None, deny=2, attempts=3, owners=2)]
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / 'choice.vive'
            for body in (direct, saved):
                source.write_text(body)
                check_calls(source, calls, replay.files.CORE)


if __name__ == '__main__':
    unittest.main()
