"""Private file policies share a provider without sharing their source owners."""
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.modules.resources import replay
from surface.tests.native import Diagnostic, request
from surface.tools import context


class ResourceModules(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.source, self.provider = replay.stage(Path(temp.name))
        self.policy = self.source.with_name('policy.vive')
        self.entry = self.source.with_name('entry.vive')

    def test_each_worker_settles_through_its_lexical_provider(self):
        for name, worker in [('run', 'worker'), ('mirrored', 'mirror')]:
            functions = context.inspect(self.entry, name, dependencies=True)['functions']
            self.assertEqual(functions[name]['calls'], [f'{worker}.vive::run'])
            self.assertEqual(functions[f'{worker}.vive::finish']['calls'],
                             ['../../resources/nested/library.vive::finish'])
            self.assertNotIn('finish', functions)
        self.provider.unlink()
        with self.assertRaises(Diagnostic) as caught:
            request('check', path=self.entry)
        self.assertEqual(caught.exception.code, 'S_IMPORT')
        self.assertEqual(Path(caught.exception.token.source).name, 'policy.vive')

    def test_owners_and_helpers_remain_private(self):
        original = self.entry.read_text()
        for change, reason in [
            (original + '\nfn inspect(x:w.Lease):word => 0\n', 'w.Lease'),
            (original + '\nfn fake():word => w.finish(0)?\n', 'w.finish'),
            (original.replace('):w.Report', '):m.Report'), 'w.Report'),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=self.entry, source=change)

    def test_explicitly_exporting_both_owners_keeps_them_distinct(self):
        text = self.policy.read_text().replace('resource Lease', 'pub resource Lease')
        self.policy.write_text(text.replace('  fn finish(', '  pub fn finish('))
        use = self.entry.read_text() + '\nfn end(take x:w.Lease)\n  w.finish(move x)?\n'
        request('check', path=self.entry, source=use)
        with self.assertRaisesRegex(Diagnostic, 'm.Lease'):
            request('check', path=self.entry, source=use.replace('w.finish', 'm.finish'))

    def test_invalid_terminal_replies_and_checked_failures(self):
        by_id = {row['id']: row for row in replay.CASES}
        names = ['inner-open-and-close-0', 'invalid-inner-open-payload',
                 'trap-finalizer-payloads-are-not-reguarded', 'invalid-inner-close-err',
                 'invalid-outer-close-ok', 'invalid-read-success', 'invalid-read-refusal']
        replay.check_model(self.source, self.provider, [by_id[name] for name in names])

    def test_replacing_the_read_owner_changes_the_observed_byte(self):
        case = replay.CASES[0]
        replay.check_model(self.source, self.provider, [case])
        self.policy.write_text(self.policy.read_text().replace('result = read(edit first)?',
                                                              'result = read(edit second)?'))
        check_calls(self.source, [Call('run', tuple(case['inputs']), [0, 9, 0, 0])], replay.CORE)

    def test_caller_owner_survives_work_and_releases_on_refusal(self):
        self.provider.write_text(replay.model(replay.CASES[0]['provider']))
        self.source.write_text(self.source.read_text() + """
pub fn held(flow:word):word
  let local:owner
  owner.from local 7 ?
  using local
  tag value a b := run(flow, 4)?
  return value + local[0]
""")
        check_calls(self.source, [Call('held', (0,), 12, owners=1),
                                  Call('held', (1,), None, owners=1)], replay.CORE)


if __name__ == '__main__':
    unittest.main()
