"""Result order belongs to the declaration and provider bindings belong to that snapshot."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.operations.read_receiver import replace_once, write_pair
from surface.tests.operations.settlement.nested.source.ordering.check import (
    FORWARD, HEADER, PAIR, PROVIDER, provider_cases, reference, rows)
from surface.tools.native_frontend import Diagnostic, request


class ResultOrder(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)

    def test_reordering_provider_preserves_names_but_changes_stale_positional_call(self):
        for name, provider, client, expected in provider_cases(self.work):
            with self.subTest(case=name):
                path = write_pair(self.work, provider, client)
                if expected['ok']:
                    self.assertEqual(reference(path), dict(status='ok', result=expected['words']))
                else:
                    self.assertEqual(reference(path), dict(status='err', result=None))

    def test_declaration_order_survives_renaming_and_branch_selection(self):
        for name, provider, client, expected in rows():
            if name in ('rename', 'crossed', 'success_words', 'child_refusal_words'):
                with self.subTest(case=name):
                    path = write_pair(self.work, provider, client)
                    self.assertEqual(reference(path)['result'], expected['words'])

    def test_private_issuers_and_incomplete_rows_reject(self):
        write_pair(self.work, PROVIDER, PAIR + FORWARD)
        for old, new, reason in [
            ('fixture_pair)', 'fixture_pair, fixture_ready)', 'does not export'),
            ('fixture_pair)', 'fixture_pair, decode_ack)', 'does not export'),
            ('first second:word', 'first first:word', 'duplicate'),
            ('return left, right', 'return left', 'expected 2 return values'),
            ('return left, right', 'return ready, right', 'expected word'),
        ]:
            with self.subTest(change=new), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=self.work / 'client.vive', source=replace_once(PAIR, old, new) + FORWARD)

    def test_forty_shared_continuations_execute_once_per_call(self):
        provider = PROVIDER + '''pub proc tick(slot:slice<word>, count:word) ok = err =
  add count count 1
  eq count 20 else miss
  return ok
miss:
  return err
end
'''
        body = replace_once(HEADER, 'fixture_pair)', 'fixture_pair, tick)') + '  count := 0\n'
        for i in range(40):
            body += f'  invoke tick(slot, count) else resume_{i}\n  resume_{i}:\n'
        path = write_pair(self.work, provider, body + '  return count, 1\n' + FORWARD)
        self.assertEqual(reference(path)['result'], [40, 1])
