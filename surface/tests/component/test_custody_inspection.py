# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Actual host Graph/checking with simulated provider, Git and worker.

Pre-code behavior cases are recorded beside the private inspection contract.
Known manual Source/facts are inert inputs, not producer/runtime approval.
"""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.compiler import authored_sites, custody_facts
from surface.compiler.model import Diagnostic
from surface.compiler.modules import Graph
from surface.tools import context, custody_dependencies, custody_observation, custody_provider
from surface.tools import custody_runner, custody_selection, edit, provider_snapshot, resource_edit
from surface.tools.checked_snapshot import SnapshotUnavailable
from surface.tools.sealed_query import QueryUnavailable, SealedQuery

from surface.tools import custody_inspection as join
DATA = ROOT/'surface/tests/context/scope-origins/captured/parser95df/positives'


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode()


def object_id(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def fixture(name, size, digest):
    raw = (DATA/name).read_bytes()
    if len(raw) != size or object_id(raw) != digest:
        raise ValueError('independent fixed fixture differs')
    return json.loads(raw)


class PrivateJoinCases(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='vive-private-join-unit-')
        self.addCleanup(temporary.cleanup); self.directory = Path(temporary.name).resolve()
        manual = fixture('ORIGINAL-POSITIVES.json', 15870, 'c00bef909345f799a6c2ec73f1ebfd8c8928f767')
        self.text = manual['sources'][0]['source_utf8']
        self.facts = deepcopy(manual['records'][0]['expected_facts'])
        self.path = self.directory/'lease_prefix.vive'; self.path.write_text(self.text)
        self.requested = self.path
        self.provider_path = self.directory/'provider.vive'
        inputs = fixture('INPUTS.json', 6186, '2f2ad1ddcf7b5c31a82a174ca976ff4886aea575')
        self.provider_text = inputs['provider_utf8']; self.provider_path.write_text(self.provider_text)
        self.helper = self.directory/'z_helper.vive'; self.helper.write_text('# complete extra provider row\n')
        interface = fixture('PROVIDER-INTERFACE.json', 3099, '58cd334ea3f396f7c7cdb41bc7c680a9536f9071')['interface']
        self.interface = deepcopy(interface); self.interface['future'] = dict(flag=True, ordered=[3, 1], exact=2**60+1)
        self.provider_rows = [(str(self.provider_path), self.provider_text), (str(self.helper), self.helper.read_text())]
        self.source_rows = [(str(self.path), str(self.path), self.text.encode())]
        base = fixture('DEPENDENCY-BASE.json', 7363, '77bb48f43faa83678c3430856a0fa3ac94b5cc5c')['base']
        self.base = deepcopy(base)
        self.producer = {k:deepcopy(base[k]) for k in ('capture', 'limits', 'trust')}
        self.producer['query'] = {k:deepcopy(v) for k, v in base['query'].items()
                                  if k not in ('requested_artifact', 'requested_build_record')}
        self.header = fixture('HEADERS.json', 6059, '55d30238357fba237c42b13e693efe98936b8f07')['by_mode']['0']
        self.worker_selection = join.WorkerSelection(str(self.directory/'installation'), '/selected/python',
            str(self.directory/'query.elf'), str(self.directory/'owner.json'), 0,
            canonical(self.header), canonical(self.producer))
        self.selection = custody_selection.Selection(3, (11, 1, 11, 7), 2, (14, 3, 14, 5))
        self.entry = 'worker'; self.checked_profile = 'control'; self.events = []; self.checked = []
        self.worker_hook = None; self.second_query = None
        self.query = SealedQuery(-1, (0, 0, 0), self.producer['query']['artifact_blob'], self.producer['query']['build_record_blob'])
        self.snapshot = patch.object(self.query, 'snapshot', side_effect=self.snapshot_result).start()
        self.addCleanup(patch.stopall)
        for module in (edit, custody_provider, provider_snapshot):
            patch.object(module, 'revision', side_effect=object_id).start()
        self.prepare = patch.object(custody_runner, 'prepare_request', side_effect=self.prepare_result).start()
        self.run_worker = patch.object(custody_runner, 'run_worker', side_effect=self.worker_result).start()
        self.objects = patch.object(custody_dependencies, 'observe_objects', wraps=custody_dependencies.observe_objects).start()
        self.index = patch.object(authored_sites, 'index_scope_origins', side_effect=AssertionError('parent origin index forbidden')).start()
        self.collect = patch.object(custody_facts, 'collect_entry', side_effect=AssertionError('parent collector forbidden')).start()
        patch.object(SealedQuery, 'capture', side_effect=AssertionError('no capture')).start()
        patch('subprocess.Popen', side_effect=AssertionError('no actual process/query/build')).start()
        real_check, real_describe = Graph.check, context.describe
        def check(graph, *args, **kwargs):
            self.events.append('ordinary-check'); answer = real_check(graph, *args, **kwargs)
            self.graph = graph; self.checked.append(answer); return answer
        def describe(checked, *args, **kwargs):
            self.assertIs(checked, self.checked[-1]); self.events.append('same-model-context')
            return real_describe(checked, *args, **kwargs)
        patch.object(Graph, 'check', check).start(); patch.object(context, 'describe', side_effect=describe).start()

    def snapshot_result(self, *args, **kwargs):
        self.events.append('host-provider')
        if self.snapshot.call_count == 2 and self.second_query is not None:
            return self.second_query()
        return self.envelope()

    def envelope(self):
        return dict(version=1, entry=str(self.provider_path), sources=[list(row) for row in self.provider_rows], interface=deepcopy(self.interface))

    def expected_request(self):
        return dict(schema='internal-captured-bridge-request/1', source=str(self.requested), provider=str(self.provider_path),
            artifact=self.worker_selection.artifact, build_record=self.worker_selection.build_record, selection=self.selection.as_json())

    def expected_dependencies(self):
        # Independent literal projection, never the new join or factory output.
        query = deepcopy(self.producer['query']); query.update(requested_artifact=self.worker_selection.artifact,
                                                              requested_build_record=self.worker_selection.build_record)
        return dict(kind='internal-captured-scope-origins-dependencies/1', public_revision=False,
            capture=deepcopy(self.producer['capture']), source=dict(requested=str(self.requested), canonical_entry=str(self.path),
                files=[dict(logical=l, canonical=c, bytes=len(raw), blob=object_id(raw)) for l,c,raw in self.source_rows]),
            provider=dict(requested=str(self.provider_path), canonical_entry=str(self.provider_path),
                files=[dict(canonical=p, bytes=len(text.encode()), blob=object_id(text.encode())) for p,text in self.provider_rows],
                interface_blob=object_id(canonical(self.interface)), interface_bytes=len(canonical(self.interface))),
            query=query, selection=self.selection.as_json(), source_profile=self.base['source_profile'],
            source_graph_limits=deepcopy(self.base['source_graph_limits']), limits=deepcopy(self.producer['limits']),
            anchor=str(self.path.parent), origins=dict(kind='internal-scope-origins/1', trace_authored_origins=True,
                parse_source_name=self.path.name, checked_source_profile=self.checked_profile), trust=self.producer['trust'])

    def prepare_result(self, directory, request):
        self.events.append('prepare-worker'); self.assertEqual(directory, self.worker_selection.installation)
        self.assertEqual(request, self.expected_request())
        return SimpleNamespace(stdin=b'unit-only prepared complete stdin', request_bytes=canonical(request))

    def worker_result(self, prepared, **kwargs):
        self.events.append('worker'); self.assertEqual(kwargs, dict(interpreter='/selected/python', cwd=str(self.path.parent), optimize=0))
        result = dict(status='collected-internal-captured-bridge', facts=deepcopy(self.facts), dependencies=self.expected_dependencies(),
            query_admission='checked-provider-observations', core_admission='not-run', public_basis=False)
        raw = canonical({**deepcopy(self.header), 'result':result})+b'\n'
        self.raw_result = subprocess.CompletedProcess(['simulated-worker'], 0, raw, b'')
        if self.worker_hook is not None:self.worker_hook()
        return self.raw_result

    def inspect(self, **kwargs):
        return join.inspect_owned(self.requested, self.entry, self.provider_path, self.selection,
                                  query=self.query, worker_selection=self.worker_selection, **kwargs)

    def test_success_same_checked_context_complete_join_and_final_host_observation(self):
        answer = self.inspect()
        self.assertEqual(answer.facts, self.facts); self.assertIsNot(answer.facts, self.facts)
        self.assertEqual(answer.request, self.expected_request())
        self.assertIs(answer.worker_result, self.raw_result)
        self.assertEqual(answer.dependencies.value, self.expected_dependencies())
        self.assertEqual(answer.legacyreply['validation'], 'surface-check-passed')
        self.assertEqual(answer.legacyreply['context_status'], 'checked-signatures')
        self.assertEqual(self.events, ['host-provider', 'ordinary-check', 'same-model-context', 'prepare-worker', 'worker', 'host-provider'])
        self.assertEqual(self.snapshot.call_count, 2)
        self.assertEqual(self.snapshot.call_args_list[0], self.snapshot.call_args_list[1])
        self.assertEqual(self.snapshot.call_args.kwargs['cwd'], self.path.parent)
        self.index.assert_not_called(); self.collect.assert_not_called()

    def test_selector_shape_and_source_parse_precede_provider_query(self):
        with self.assertRaises(custody_selection.SelectionError):
            join.inspect_owned(self.path, self.entry, self.provider_path, self.selection.as_json(), query=self.query, worker_selection=self.worker_selection)
        self.path.write_text('module broken; worker(')
        with self.assertRaises(Diagnostic):self.inspect()
        self.path.write_text(self.text)
        for entry in ('open_reader', 'absent_entry'):
            with self.assertRaises(edit.EditError) as caught:
                join.inspect_owned(self.path, entry, self.provider_path, self.selection, query=self.query, worker_selection=self.worker_selection)
            self.assertEqual(caught.exception.code, 'E_ENTRY')
        self.snapshot.assert_not_called(); self.prepare.assert_not_called(); self.objects.assert_not_called()

    def test_unused_source_error_wins_and_finishes_without_origins_or_worker(self):
        self.path.write_text(self.text.replace('return Err(Code(wide));', 'return Err(missing_code);'))
        self.selection = custody_selection.Selection(999, (11, 1, 11, 7), 2, (14, 3, 14, 5))
        answer = self.inspect()
        self.assertEqual(answer.legacyreply['diagnostic']['code'], 'S_NAME')
        self.assertEqual(answer.legacyreply['context_status'], 'unavailable-surface-check-failed')
        self.assertNotIn('context', answer.legacyreply)
        self.assertIsNone(answer.facts); self.assertIsNone(answer.request); self.assertIsNone(answer.worker_result)
        self.assertEqual(self.snapshot.call_count, 2)
        self.objects.assert_not_called(); self.prepare.assert_not_called(); self.index.assert_not_called(); self.collect.assert_not_called()

    def test_private_actual_entry_ordinal_and_span_association_after_whole_check(self):
        for entry, selected in [('run', self.selection), ('fallback_trap', self.selection),
                ('worker', custody_selection.Selection(2, (11, 1, 11, 7), 2, (14, 3, 14, 5))),
                ('worker', custody_selection.Selection(3, (11, 2, 11, 8), 2, (14, 3, 14, 5)))]:
            with self.subTest(entry=entry, selection=selected):
                with self.assertRaises(ValueError):
                    join.inspect_owned(self.path, entry, self.provider_path, selected, query=self.query, worker_selection=self.worker_selection)
                self.assertTrue(self.checked)
        self.prepare.assert_not_called(); self.objects.assert_not_called()

    def test_parent_query_artifact_and_owner_binding_before_first_use(self):
        for field in ('artifact_blob', 'record_blob'):
            with patch.object(self.query, field, '0'*40), self.assertRaises(ValueError):self.inspect()
        self.snapshot.assert_not_called(); self.prepare.assert_not_called()

    def test_full_metadata_and_source_order_are_preserved_without_profile_inference(self):
        # This scalar/multi-file capsule tests metadata orchestration only;
        # a real captured origin producer may reject its unsupported profile.
        self.path = self.directory/'client.vive'; self.requested = self.path
        self.text = 'module joined;\nimport zeta;\nimport alpha;\npub domain Count = 0..9;\nchoose(n:Count) -> Count { return n; }\n'
        self.path.write_text(self.text)
        zeta, alpha = self.directory/'zeta.vive', self.directory/'alpha.vive'
        zeta.write_text('module zeta; pub domain Z = 0..1;\n'); alpha.write_text('module alpha; pub domain A = 0..1;\n')
        self.source_rows = [(str(p), str(p), p.read_bytes()) for p in (self.path, zeta, alpha)]
        self.entry = 'choose'; self.selection = custody_selection.Selection(0, (5, 1, 5, 7), 0, (5, 28, 5, 34))
        function = dict(file='client.vive', ordinal=0, name_span=[5, 1, 5, 7], name='choose')
        self.facts = dict(status='collected-internal', site=dict(function=function, ordinal=0, head_span=[5, 28, 5, 34], kind='return'),
            live=[], function_return_requires=[], loop=None, bindings=[], trap_duty=[], name_resolution={},
            return_contract='joined.Count', domains={'joined.Count':[0, 9]}, core_admission='not-run',
            boundary='Internal observation only; source/provider/compiler/query freshness and public reply budgets unbound.')
        self.checked_profile = 'readonly-bytes'
        answer = self.inspect(); deps = answer.dependencies.value
        self.assertEqual(deps, self.expected_dependencies())
        self.assertEqual([r['canonical'] for r in deps['source']['files']], [str(self.path), str(zeta), str(alpha)])
        self.assertEqual(answer.provider.interface['future'], self.interface['future'])

    def test_same_source_revision_changed_complete_interface_refuses_final_join(self):
        def changed():
            value = self.envelope(); value['interface']['future']['ordered'].reverse(); return value
        self.second_query = changed
        with self.assertRaises(SnapshotUnavailable) as caught:self.inspect()
        self.assertEqual(caught.exception.reason, 'provider-changed')
        self.assertEqual(self.run_worker.call_count, 1); self.assertEqual(self.snapshot.call_count, 2)

    def test_late_source_and_equal_byte_requested_parent_alias_change_suppress_result(self):
        self.worker_hook = lambda:self.path.write_text(self.text+'\n')
        with self.assertRaises(edit.EditError) as caught:self.inspect()
        self.assertEqual(caught.exception.code, 'E_STALE'); self.assertEqual(self.snapshot.call_count, 2)
        self.path.write_text(self.text); self.snapshot.reset_mock()
        first, second = self.directory/'first', self.directory/'second'; first.mkdir(); second.mkdir()
        for directory in (first, second):(directory/'lease_prefix.vive').write_text(self.text)
        alias = self.directory/'active'; alias.symlink_to(first, target_is_directory=True)
        self.path = first/'lease_prefix.vive'; self.requested = alias/'lease_prefix.vive'
        self.source_rows = [(str(self.path), str(self.path), self.text.encode())]
        def retarget():
            next_alias = self.directory/'next'; next_alias.symlink_to(second, target_is_directory=True); next_alias.replace(alias)
        self.worker_hook = retarget
        with self.assertRaises(edit.EditError) as caught:self.inspect()
        self.assertEqual(caught.exception.code, 'E_STALE'); self.assertEqual(self.snapshot.call_count, 2)

    def test_raw_unqualified_worker_failure_and_transport_first_cause_are_preserved(self):
        refusal = {**deepcopy(self.header), 'result':dict(status='source-rejected', core_admission='not-run',
            diagnostic=dict(code='S_NAME', message='unbound name missing_code', line=20, column=45, source='unused.vive'))}
        for rc, stdout, reason in [(2, b'{"status":"unavailable","reason":"reply-budget"}\n', 'process-result'),
                (0, b'not-json\n', 'json-profile'), (0, canonical(refusal)+b'\n', 'result')]:
            self.snapshot.reset_mock()
            raw = subprocess.CompletedProcess(['simulated-worker'], rc, stdout, b'')
            self.run_worker.side_effect = None; self.run_worker.return_value = raw
            with self.assertRaises(custody_observation.ObservationError) as caught:self.inspect()
            self.assertEqual(caught.exception.reason, reason); self.assertIs(caught.exception.worker_result, raw)
            self.assertEqual(caught.exception.worker_request, self.expected_request())
            self.assertEqual(caught.exception.worker_stdin, b'unit-only prepared complete stdin')
            self.assertEqual(self.snapshot.call_count, 1)
        for failure in (subprocess.TimeoutExpired(['simulated'], 600, output=b'partial\x00', stderr=b'err'),
                        custody_runner.OutputBudgetExceeded(subprocess.CompletedProcess(['simulated'], 0, b'x'*16385, b'whole err'))):
            self.snapshot.reset_mock(); self.run_worker.side_effect = failure
            with self.assertRaises(type(failure)) as error:self.inspect()
            self.assertIs(error.exception, failure); self.assertEqual(self.snapshot.call_count, 1)

    def test_final_provider_error_precedes_stale_source_and_keeps_cause(self):
        failure = QueryUnavailable('query-timeout')
        def late_source():
            self.path.write_text(self.text+'\n')
            self.final_source = patch.object(self.graph, 'unchanged', return_value=False).start()
        self.worker_hook = late_source
        def refused():raise failure
        self.second_query = refused
        with self.assertRaises(QueryUnavailable) as caught:self.inspect()
        self.assertIs(caught.exception, failure); self.final_source.assert_not_called()

    def test_legacy_dictionary_matches_existing_context_inspection(self):
        answer = self.inspect()
        with patch.object(provider_snapshot, 'capture', side_effect=lambda *a, **k:provider_snapshot.decode(self.provider_path, self.envelope())):
            legacy = resource_edit.inspect(self.path, self.entry, self.provider_path, include_context=True)
        self.assertEqual(answer.legacyreply, legacy)
        self.assertNotIn('facts', legacy); self.assertNotIn('custody_basis', legacy); self.assertNotIn('dependencies', legacy)


if __name__ == '__main__':
    unittest.main()
