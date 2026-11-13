"""Inspection staging/finalization; provider metadata is a component fixture."""
from contextlib import redirect_stderr, redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Diagnostic
from surface.compiler.modules import Graph
from surface.tools import context, edit, edit_command, provider_snapshot, resource_edit

SOURCE = '''module inspection;
domain Count = 0..9;
choose(n:Count) -> Count { return n; }
unused(n:Count) -> Count { return n; }
pub run(n:Count) -> Count { return choose(n); }
'''


class ResourceInspectionObservation(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.path, self.provider = self.root/'client.vive', self.root/'provider.vive'
        self.path.write_text(SOURCE)
        self.provider.write_text('component provider source\n')
        self.metadata = dict(procedures=[], nominals=[], future=dict(ratio=0.5))
        capture = patch.object(provider_snapshot, 'capture', side_effect=self.capture_provider)
        self.capture = capture.start(); self.addCleanup(capture.stop)
        # Preserve Git's blob algorithm without allowing any process, including
        # an accidental Core query/build, in this dedicated component corpus.
        def revision(raw):
            return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
        for module in (edit, provider_snapshot):
            mock = patch.object(module, 'revision', side_effect=revision)
            mock.start(); self.addCleanup(mock.stop)
        process = patch('subprocess.Popen', side_effect=AssertionError('unexpected process'))
        self.process = process.start(); self.addCleanup(process.stop)

    def capture_provider(self, path, **_):
        return provider_snapshot.decode(path, dict(version=1, entry=str(self.provider),
            sources=[[str(self.provider), self.provider.read_text()]], interface=self.metadata))

    def inspect(self, **kwargs):
        return resource_edit.inspect(self.path, 'choose', self.provider, **kwargs)

    def test_capture_owns_graph_root_provider_and_defers_final_recheck(self):
        observation = resource_edit._capture_inspection(
            self.path, 'choose', self.provider, include_context=True)
        self.assertIs(observation.root, observation.graph.modules[observation.graph.entry])
        self.assertIs(observation.provider.interface, self.metadata)
        self.assertEqual(self.capture.call_count, 1)
        self.assertEqual(observation.reply['body'], '{ return n; }')
        self.assertEqual(observation.reply['context']['functions']['choose']['body'], '{ return n; }')
        reply = resource_edit._finish_inspection(observation)
        self.assertEqual(reply, observation.reply)
        self.assertIsNot(reply, observation.reply)
        reply['body'] = '{ return false; }'
        reply['context']['functions']['choose']['body'] = '{ return false; }'
        self.assertEqual(observation.reply['body'], '{ return n; }')
        self.assertEqual(observation.reply['context']['functions']['choose']['body'], '{ return n; }')
        self.assertEqual(self.capture.call_count, 2)
        self.process.assert_not_called()

    def test_capture_retains_requested_parent_alias_and_effective_profile(self):
        alias = self.root/'by-name'
        alias.symlink_to(self.root, target_is_directory=True)
        requested = alias/self.path.name
        observation = resource_edit._capture_inspection(requested, 'choose', self.provider)
        self.assertEqual(observation.graph.requested_entry, requested)
        self.assertEqual(observation.graph.entry, self.path)
        self.assertNotEqual(observation.graph.requested_entry, observation.graph.entry)
        self.assertEqual(observation.checked_source_profile, 'readonly-bytes')
        self.assertNotIn('checked_source_profile', observation.reply)
        self.assertNotIn('requested_source', observation.reply)
        self.assertEqual(self.capture.call_count, 1)

    def test_entry_alias_retarget_during_context_rejects_inspection(self):
        describe = context.describe
        for same_bytes in (True, False):
            with self.subTest(same_bytes=same_bytes):
                case = self.root/('equal' if same_bytes else 'different')
                first, second = case/'first', case/'second'
                first.mkdir(parents=True); second.mkdir()
                (first/'client.vive').write_text(SOURCE)
                changed = SOURCE if same_bytes else SOURCE.replace('return n;', 'return 0;', 1)
                (second/'client.vive').write_text(changed)
                alias = case/'active'; alias.symlink_to(first, target_is_directory=True)
                before = self.capture.call_count

                def retarget(checked, *args, **kwargs):
                    result = describe(checked, *args, **kwargs)
                    replacement = case/'next'
                    replacement.symlink_to(second, target_is_directory=True)
                    replacement.replace(alias)
                    return result

                with patch.object(context, 'describe', side_effect=retarget), \
                     self.assertRaises(edit.EditError) as error:
                    resource_edit.inspect(alias/'client.vive', 'choose', self.provider,
                                          include_context=True)
                self.assertEqual(error.exception.code, 'E_STALE')
                self.assertEqual(self.capture.call_count, before+2)
                self.assertEqual((first/'client.vive').read_text(), SOURCE)
                self.assertEqual((alias/'client.vive').read_text(), changed)

    def test_source_capture_then_provider_then_same_checked_context_then_final_checks(self):
        events, checked_models = [], []
        read, parse, check, describe = edit.read_source, edit.source_graph, Graph.check, context.describe
        unchanged, capture = Graph.unchanged, self.capture_provider

        def read_source(*args, **kwargs):
            events.append('read-source'); return read(*args, **kwargs)

        def source_graph(*args, **kwargs):
            events.append('source-graph'); return parse(*args, **kwargs)

        def check_graph(graph, *args, **kwargs):
            events.append('check'); checked = check(graph, *args, **kwargs)
            checked_models.append(checked); return checked

        def describe_checked(checked, *args, **kwargs):
            events.append('context')
            self.assertIs(checked, checked_models[0])
            return describe(checked, *args, **kwargs)

        def current(graph):
            events.append('source-current'); return unchanged(graph)

        def provider(*args, **kwargs):
            events.append('provider'); return capture(*args, **kwargs)

        with patch.object(edit, 'read_source', side_effect=read_source), \
             patch.object(edit, 'source_graph', side_effect=source_graph), \
             patch.object(Graph, 'check', check_graph), \
             patch.object(Graph, 'unchanged', current), \
             patch.object(context, 'describe', side_effect=describe_checked), \
             patch.object(provider_snapshot, 'capture', side_effect=provider):
            reply = self.inspect(include_context=True)
        self.assertEqual(events, ['read-source', 'source-graph', 'source-current',
            'provider', 'check', 'source-current', 'context', 'provider', 'source-current'])
        self.assertEqual(len(checked_models), 1)
        self.assertEqual(reply['context']['callers'], ['run'])
        self.assertEqual(reply['context']['omitted_functions'], 2)

    def test_invalid_unused_body_suppresses_context_but_still_finishes(self):
        self.path.write_text(SOURCE.replace('unused(n:Count) -> Count { return n; }',
                                           'unused(n:Count) -> Count { return missing; }'))
        with patch.object(context, 'describe') as describe:
            reply = self.inspect(include_context=True)
        self.assertEqual(reply['validation'], 'surface-check-failed')
        self.assertEqual(reply['diagnostic']['code'], 'S_NAME')
        self.assertEqual(reply['diagnostic']['line'], 4)
        self.assertEqual(reply['context_status'], 'unavailable-surface-check-failed')
        self.assertNotIn('context', reply)
        describe.assert_not_called()
        self.assertEqual(self.capture.call_count, 2)

    def test_source_parse_and_entry_failures_precede_provider_capture(self):
        self.path.write_text('module inspection; domain Count = 0..9; choose(')
        with self.assertRaises(Diagnostic):
            self.inspect(include_context=True)
        self.path.write_text(SOURCE.replace('choose', 'other'))
        with self.assertRaises(edit.EditError) as caught:
            self.inspect(include_context=True)
        self.assertEqual(caught.exception.code, 'E_ENTRY')
        self.capture.assert_not_called()

    def test_finish_keeps_provider_failure_before_source_failure(self):
        observation = resource_edit._capture_inspection(self.path, 'choose', self.provider)
        failure = edit.EditError('E_STALE', 'provider changed first')
        with patch.object(provider_snapshot.ProviderSnapshot, 'require_current', side_effect=failure) as provider, \
             patch.object(observation.graph, 'unchanged', return_value=False) as source:
            with self.assertRaises(edit.EditError) as caught:
                resource_edit._finish_inspection(observation, lake='selected-lake',
                                                recheck='sources', core_query='compiled')
        self.assertIs(caught.exception, failure)
        provider.assert_called_once_with(lake='selected-lake', mode='sources', engine='compiled')
        source.assert_not_called()

    def test_late_provider_and_source_changes_emit_no_partial_inspection(self):
        describe = context.describe
        for target in (self.provider, self.path):
            original = target.read_bytes()

            def mutate(*args, **kwargs):
                selected = describe(*args, **kwargs)
                target.write_bytes(original+b'\n// concurrent change\n')
                return selected

            out, err = io.StringIO(), io.StringIO()
            with self.subTest(target=target.name), patch.object(context, 'describe', side_effect=mutate), \
                 redirect_stdout(out), redirect_stderr(err):
                code = edit_command.main(['inspect', str(self.path), '--entry', 'choose',
                    '--core-library', str(self.provider), '--context'])
                self.assertEqual((code, out.getvalue()), (2, ''))
                self.assertEqual(json.loads(err.getvalue())['code'], 'E_STALE')
            target.write_bytes(original)

    def test_legacy_interface_remains_mutable_and_is_not_strict_integer_json(self):
        check = Graph.check

        def mutate(graph, root, library=None):
            self.assertIs(library.interface, self.metadata)
            library.interface['future']['ratio'] = 0.25
            return check(graph, root, library)

        with patch.object(Graph, 'check', mutate):
            reply = self.inspect(include_context=True)
        self.assertEqual(reply['validation'], 'surface-check-passed')
        self.assertEqual(self.metadata['future']['ratio'], 0.25)
        self.assertEqual(self.capture.call_count, 2)

    def test_invalid_inspection_options_still_refuse_before_any_read(self):
        with patch.object(edit, 'read_source') as read:
            for options in (dict(recheck='cached'), dict(core_query='other'), dict(include_context=1)):
                with self.subTest(options=options), self.assertRaises(ValueError):
                    self.inspect(**options)
        read.assert_not_called()
        self.capture.assert_not_called()

    def test_prepared_source_and_owned_provider_render_without_recapture_or_reparse(self):
        legacy = self.inspect(include_context=True)
        self.capture.reset_mock()
        graph, root, span = resource_edit._prepare_inspection(self.path, 'choose')
        self.capture.assert_not_called()
        captured = self.capture_provider(self.provider)  # Explicit component metadata, not Core admission.
        check, describe = Graph.check, context.describe
        models = []

        def check_graph(*args, **kwargs):
            checked = check(*args, **kwargs)
            models.append(checked)
            return checked

        def describe_checked(checked, *args, **kwargs):
            self.assertEqual(len(models), 1)
            self.assertIs(checked, models[0])
            return describe(checked, *args, **kwargs)

        with patch.object(edit, 'read_source', side_effect=AssertionError('already read')), \
             patch.object(edit, 'source_graph', side_effect=AssertionError('already parsed')), \
             patch.object(resource_edit, 'selected_span', side_effect=AssertionError('already selected')), \
             patch.object(provider_snapshot, 'capture', side_effect=AssertionError('already owned')), \
             patch.object(provider_snapshot.ProviderSnapshot, 'require_current',
                          side_effect=AssertionError('finalization is separate')), \
             patch.object(Graph, 'check', check_graph), \
             patch.object(context, 'describe', side_effect=describe_checked):
            observation = resource_edit._check_inspection(
                graph, root, span, 'choose', captured, include_context=True)
        self.assertEqual(len(models), 1)
        self.assertIs(observation.graph, graph)
        self.assertIs(observation.root, root)
        self.assertIs(observation.provider, captured)
        self.assertEqual(observation.reply, legacy)
        self.assertEqual(resource_edit._finish_inspection(observation), legacy)
        self.assertEqual(self.capture.call_count, 1)  # Only the final legacy provider recheck.

    def test_missing_source_never_reaches_capture_or_check_render(self):
        self.path.unlink()
        with patch.object(resource_edit, '_check_inspection') as render:
            with self.assertRaises(FileNotFoundError):
                self.inspect(include_context=True)
        self.capture.assert_not_called()
        render.assert_not_called()


if __name__ == '__main__':
    unittest.main()
