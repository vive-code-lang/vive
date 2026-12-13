"""Resource cleanup follows the defining module through scalar callers."""
from importlib import import_module
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.native import Diagnostic, request
from surface.tools import context
from surface.tools.authored_source import Graph

replay = import_module('surface.tests.resources.failure-scope.modules.check')


class ModuleFailureScopes(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.observer, self.provider, self.peer = replay.stage(Path(temp.name))
        self.entry = self.observer.with_name('entry.vive')

    def test_both_workers_call_the_provider_despite_a_local_namesake(self):
        for entry, origin in [('run', 'worker'), ('mirrored', 'mirror')]:
            functions = context.inspect(self.entry, entry, dependencies=True)['functions']
            self.assertEqual(functions[entry]['calls'], [origin + '.vive::run'])
            self.assertEqual(functions[origin + '.vive::settle']['calls'],
                             ['../../stored-choice/lossless/provider.vive::close_choice'])
        replay.script(self.provider, self.peer, (0, 1, 1, 0))
        args = (0, 1, 7, 11, 1)
        check_calls(self.observer, [Call('replace', args, [1, 3], attempts=2),
                                    Call('keep', args, [1, 2], attempts=2)], replay.CORE)

    def test_private_helper_and_mismatched_result_refuse(self):
        original = self.entry.read_text()
        for candidate, reason in [
            (original.replace('w.run(a, b, x, y, flow)', 'w.primary(flow)'), 'w.primary'),
            (original.replace('Result<w.Total,w.Code>', 'Result<m.Total,m.Code>'), 'Result<w.Total,w.Code>'),
            (original + '\nfn unused():word => missing\n', 'missing'),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=self.entry, source=candidate)
        self.assertEqual(self.entry.read_text(), original)

    def test_live_caller_owner_survives_imported_work(self):
        replay.script(self.provider, self.peer, (0, 0, 0, 0))
        self.observer.write_text(self.observer.read_text() + """
pub fn held(flow:word) -> tag payload:word
  let local:owner
  owner.from local 12 ?
  using local
  kind value := replace(0, 1, 7, 11, flow)?
  return kind, value + local[0]
""")
        check_calls(self.observer, [Call('held', (0,), [0, 1822], attempts=3, owners=1),
                                    Call('held', (2,), None, attempts=3, owners=1)], replay.CORE)

    def test_snapshot_tracks_the_source_of_imported_family_instances(self):
        policy = self.entry.with_name('policy.vive')
        first = policy.with_name('first.vive')
        second = policy.with_name('second.vive')
        policy.rename(first)
        second.write_bytes(first.read_bytes())
        policy.symlink_to(first.name)
        graph = Graph(self.entry, self.entry.read_bytes())
        self.assertTrue(graph.unchanged())
        policy.unlink()
        policy.symlink_to(second.name)
        self.assertFalse(graph.unchanged())
        with self.assertRaises(Diagnostic) as caught:
            graph.selection('run')
        self.assertEqual(caught.exception.code, 'S_STALE')


if __name__ == '__main__':
    unittest.main()
