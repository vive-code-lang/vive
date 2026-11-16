"""Provider-bound transaction behavior, separate from real Core execution."""
from copy import deepcopy
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import Diagnostic
from surface.tools.authored_source import Graph
from surface.tools import edit, resource_edit, provider_snapshot

HERE = Path(__file__).resolve().parents[1]/'editing/provider-snapshot/fixtures'


def interface():
    def formal(name, kind, entry, ok, err):
        return dict(name=name, ty=kind, entry=entry, ok=ok, err=err, loanFrom=None)
    word = {'kind': 'word'}
    ticket = {'kind': 'nominal', 'name': 'Ticket', 'arguments': []}
    def proc(name, formals):
        return dict(name=name, params=[], keyParams=[], orderParams=[], formals=formals)
    return dict(nominals=[dict(name='Ticket', params=[], resource=True, hostOwned=False,
        constructible=False, anchor=None, fields=[])], procedures=[
        proc('acquire', [formal('seed', word, True, True, True),
                        formal('owner', ticket, False, True, False),
                        formal('code', word, False, True, True)]),
        proc('close_ticket', [formal('owner', ticket, True, False, False),
                             formal('code', word, False, True, True)])])


class ResourceEdits(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(); self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        for source in HERE.glob('*.vive'):
            shutil.copyfile(source, self.root/source.name)
        self.path, self.provider = self.root/'client.vive', self.root/'provider.vive'
        self.original = self.path.read_bytes()
        self.metadata = interface()
        def capture(path, **_):
            # This test double supplies explicit custody metadata, not real Core
            # admission. The separate receiver exercises Core's actual snapshot.
            return provider_snapshot.decode(path, dict(version=1, entry=str(self.provider),
                sources=[[str((self.root/name).resolve()), (self.root/name).read_text()]
                    for name in ('provider.vive', 'number.vive', 'unused.vive')],
                interface=deepcopy(self.metadata)))
        capture_patch = patch.object(provider_snapshot, 'capture', side_effect=capture)
        capture_patch.start(); self.addCleanup(capture_patch.stop)
        self.before = self.inspect()

    def inspect(self, entry='choose'):
        return resource_edit.inspect(self.path, entry, self.provider)

    def test_explicit_compiled_engine_reaches_initial_and_final_captures(self):
        original_capture = provider_snapshot.capture
        with patch.object(provider_snapshot, 'capture', wraps=original_capture) as capture:
            before = resource_edit.inspect(self.path, 'choose', self.provider, core_query='compiled')
            reply = resource_edit.apply(self.path, 'choose', before['revision'], '{ return Seed(3); }',
                                        self.provider, core_query='compiled')
            self.assertEqual(reply['status'], 'applied')
            self.assertEqual(capture.call_count, 4)
            self.assertTrue(all(call.kwargs['engine'] == 'compiled' for call in capture.call_args_list))

    def apply(self, body='{ return Seed(3); }', entry='choose', expected=None):
        return resource_edit.apply(self.path, entry, expected or self.before['revision'], body, self.provider)

    def test_replaces_only_selected_body_and_returns_same_next_revision(self):
        self.path.chmod(0o640)
        result = self.apply()
        self.assertEqual(result['status'], 'applied')
        self.assertEqual(result['core_admission'], 'not-run')
        self.assertEqual(result['revision'], self.inspect()['revision'])
        self.assertNotEqual(result['revision'], self.before['revision'])
        self.assertEqual(self.path.read_bytes(), self.original.replace(b'{ return seed; }', b'{ return Seed(3); }'))
        self.assertEqual(self.path.stat().st_mode & 0o777, 0o640)
        with self.assertRaises(edit.EditError) as caught:
            self.apply()
        self.assertEqual(caught.exception.code, 'E_STALE')

    def test_oversized_resource_result_cannot_escape_inspection_budget(self):
        body = '{'+' '*65510+' return Seed(3); }'
        self.assertLess(len(body.encode()), 65536)
        with patch.object(edit.os, 'replace') as replace:
            with self.assertRaises(Diagnostic) as error:
                self.apply(body)
            self.assertEqual(error.exception.record()['code'], 'S_LIMIT')
            replace.assert_not_called()
        self.assertEqual(self.path.read_bytes(), self.original)
        self.assertFalse(list(self.root.glob('.*.edit-*')))

    def test_same_interface_provider_body_change_refuses_stale_edit(self):
        for filename in ('provider.vive', 'number.vive', 'unused.vive'):
            target = self.root/filename; original = target.read_bytes()
            target.write_bytes(original + b'\n# provider edit\n')
            with self.subTest(filename=filename), self.assertRaises(edit.EditError) as caught:
                self.apply()
            self.assertEqual(caught.exception.code, 'E_STALE')
            self.assertEqual(self.path.read_bytes(), self.original)
            target.write_bytes(original)

    def test_old_scalar_source_identity_cannot_authorize_resource_edit(self):
        with self.assertRaises(edit.EditError) as caught:
            self.apply(expected=edit.revision(self.original))
        self.assertEqual(caught.exception.code, 'E_STALE')

    def test_injection_bad_types_and_owner_leaks_leave_source_unchanged(self):
        bodies = [('{ return Seed(3); } pub injected() -> Seed { return 0; }', 'choose'),
                  ('{ return true; }', 'choose'),
                  ('{ match acquire(seed) { Err(e) => { return Err(e); } '
                   'Ok(owner) => { return Ok(seed); } } }', 'run')]
        for body, entry in bodies:
            with self.subTest(entry=entry, body=body), self.assertRaises(Diagnostic):
                self.apply(body, entry)
            self.assertEqual(self.path.read_bytes(), self.original)

    def test_bodyless_or_imported_selection_cannot_replace_a_neighbor(self):
        for name in ('acquire', 'close_ticket', 'other.choose'):
            for operation in (lambda: self.inspect(name), lambda: self.apply(entry=name)):
                with self.subTest(name=name), self.assertRaises(edit.EditError) as caught:
                    operation()
                self.assertEqual(caught.exception.code, 'E_ENTRY')
        self.assertEqual(self.path.read_bytes(), self.original)

    def test_parseable_bad_resource_module_can_be_repaired(self):
        self.path.write_text(self.original.decode().replace('return seed;', 'return missing;'))
        before = self.inspect()
        self.assertEqual(before['validation'], 'surface-check-failed')
        self.apply('{ return seed; }', expected=before['revision'])
        self.assertEqual(self.path.read_bytes(), self.original)

    def test_failure_scope_body_is_checked_and_published_as_authored(self):
        body = '{ using keep owner := acquire(seed); done := close_ticket(owner)?; return Ok(seed); }'
        self.apply(body, entry='run')
        self.assertEqual(self.inspect('run')['body'], body)

    def test_current_changed_provider_exit_contract_refuses_before_write(self):
        self.metadata['procedures'][1]['formals'][0]['err'] = True
        with self.assertRaises(Diagnostic) as caught:
            self.apply()
        self.assertEqual(caught.exception.code, 'S_LIBRARY')
        self.assertEqual(self.path.read_bytes(), self.original)

    def test_inspection_reloads_provider_import_targets_before_returning(self):
        route = self.root/'number.vive'
        first, second = self.root/'first.vive', self.root/'second.vive'
        first.write_bytes(route.read_bytes()); second.write_bytes(route.read_bytes())
        route.unlink(); route.symlink_to(first.name)
        check = Graph.selection
        def retarget(graph, entry, library=None, **options):
            checked = check(graph, entry, library, **options)
            route.unlink(); route.symlink_to(second.name)
            return checked
        with patch.object(Graph, 'selection', retarget):
            with self.assertRaises(edit.EditError) as caught:
                self.inspect()
            self.assertEqual(caught.exception.code, 'E_STALE')
        self.assertEqual(self.path.read_bytes(), self.original)

    def test_provider_or_source_change_during_check_leaves_no_temporary(self):
        check = Graph.selection
        for target in (self.provider, self.path):
            original = target.read_bytes()
            def mutate(graph, root, library=None, **options):
                checked = check(graph, root, library, **options)
                target.write_bytes(original + b'\n// outside edit\n')
                return checked
            with self.subTest(target=target.name), patch.object(Graph, 'selection', mutate):
                with self.assertRaises(edit.EditError) as caught:
                    self.apply()
                self.assertEqual(caught.exception.code, 'E_STALE')
            self.assertEqual(list(self.root.glob('.*.edit-*')), [])
            if target != self.path:
                self.assertEqual(self.path.read_bytes(), self.original)
            target.write_bytes(original)


class SourceRecheckedResourceEdits(ResourceEdits):
    """The same transaction/refusal corpus under identity-only final reloads."""
    def setUp(self):
        def sources(path, **kwargs):
            checked = provider_snapshot.capture(path, **kwargs)
            return provider_snapshot.SourceClosure(checked.requested, checked.entry,
                                                   checked.sources, checked.revision)
        source_patch = patch.object(provider_snapshot, 'capture_sources', side_effect=sources)
        source_patch.start(); self.addCleanup(source_patch.stop)
        super().setUp()

    def inspect(self, entry='choose'):
        return resource_edit.inspect(self.path, entry, self.provider, recheck='sources')

    def apply(self, body='{ return Seed(3); }', entry='choose', expected=None):
        return resource_edit.apply(self.path, entry, expected or self.before['revision'], body,
                                   self.provider, recheck='sources')


if __name__ == '__main__':
    unittest.main()
