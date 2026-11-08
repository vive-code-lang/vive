# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent metadata expectations, authored without reading the factory.

These manually constructed owned observations are not language/provider admission
or execution evidence. No query, source checking, file lookup or fixture facts
participates in constructing dependency expectations.
"""
from copy import deepcopy
from dataclasses import FrozenInstanceError
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from surface.compiler.modules import Graph
from surface.compiler.profiles import SourceProfile
from surface.tools import custody_dependencies as dependencies, resource_edit
from surface.tools.checked_snapshot import SnapshotObservation
from surface.tools.custody_provider import CustodyProvider
from surface.tools.provider_snapshot import SourceClosure
from surface.tools.sealed_query import SealedQuery


SOURCE = 'module client;\r\n# authored é\r\nfn worker() -> Bool { return true; }\r\n'
HELPER_A = b'module a;\n# first logical import, last canonical spelling\n'
HELPER_B = b'module b;\n# second logical import\n'
ENTRY = Path('/observed/canonical/client.vive')
REQUESTED = '/observed/by-name/client.vive'
PROVIDER = '/observed/provider-alias.vive'
PROVIDER_ENTRY = '/observed/core/provider.vive'
PROVIDER_SOURCES = ((PROVIDER_ENTRY, 'import helper.vive\r\n# é\r\n'),
                    ('/observed/core/helper.vive', '# complete dependency\n'))
INTERFACE = {
    'procedures': [
        {'name': 'read', 'params': [], 'keyParams': [], 'orderParams': [],
         'formals': [{'name': 'value', 'ty': {'kind': 'word'}, 'entry': False,
                      'ok': True, 'err': True}], 'public': False,
         'source': {'path': 'provider.vive', 'line': 3}},
        {'name': 'unused', 'params': [], 'keyParams': [], 'orderParams': [],
         'formals': [], 'public': True, 'future': {'ordered': [3, 1]}}],
    'nominals': [{'name': 'Opaque', 'fields': [], 'resource': True}],
    'future': {'flag': True, 'ordered': ['a', 'b'], 'exact': 1152921504606846977},
}
SELECTION = dict(function=3, function_span=[3, 4, 3, 10], statement=2, head_span=[3, 23, 3, 29])
QUERY = dict(artifact_blob='720751b17e2af30bb204c480952f007eec9962aa',
    artifact_bytes=37839408, build_record_blob='94f750fb6cdd88930206e962e282fb6b2fd83474',
    historical_build='540c6c0c66f4e9baa93104aa3425f636ea90939b',
    historical_Core_tree='babafb062254710ec3592f853e8a8a4b1271777b', checked_queries=2,
    authority='captured profile literals; same sealed read-only FD for both queries')
LIMITS = dict(max_bindings=32, max_walk_entries=8192, provider_files=128,
    provider_bytes=4194304, query_stdout=33554432, query_stderr=65536, query_seconds=120)
TRUST = ('Separate trusted loader/bootstrap, Python/stdlib, kernel exec/seals, dynamic runtime and source filesystem; '
         'historical build assertion is not source equivalence; no public basis or runtime/native theorem')


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8')


def object_blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode('ascii')+b'\0'+raw).hexdigest()


def file_row(logical, actual, raw):
    return dict(logical=str(logical), canonical=str(actual), bytes=len(raw), blob=object_blob(raw))


class CustodyDependencyControls(unittest.TestCase):
    def setUp(self):
        # Captured dependency literals were frozen before this factory. This
        # reads inert data only, not a producer, fixture receiver or oracle API.
        directory = Path(__file__).resolve().parents[3]/'surface/tests/context/scope-origins/captured/parser95df/positives'
        raw = (directory/'DEPENDENCY-BASE.json').read_bytes()
        self.assertEqual(object_blob(raw), '77bb48f43faa83678c3430856a0fa3ac94b5cc5c')
        capture = json.loads(raw)['base']['capture']
        self.assertEqual((capture['member_count'], len(capture['objects']), capture['source_bytes']), (43, 43, 493674))
        self.producer = dict(capture=deepcopy(capture), query=deepcopy(QUERY), limits=deepcopy(LIMITS), trust=TRUST)
        self.request = dict(schema='internal-captured-bridge-request/1', source=REQUESTED,
            provider=PROVIDER, artifact='/selected/query.elf', build_record='/selected/build-record.json', selection=deepcopy(SELECTION))
        self.inspection = self.observation()
        for target in ('subprocess.Popen', 'subprocess.run', 'subprocess.check_output',
                       'surface.compiler.modules.Graph.check', 'surface.compiler.modules.Graph.read',
                       'surface.tools.sealed_query.SealedQuery.capture', 'surface.tools.sealed_query.SealedQuery.snapshot'):
            guard = patch(target, side_effect=AssertionError('pure factory attempted '+target))
            guard.start(); self.addCleanup(guard.stop)

    def observation(self, interface=None, sources=PROVIDER_SOURCES):
        graph = Graph.__new__(Graph)
        graph.entry = ENTRY; graph.root = ENTRY.parent
        graph.requested_entry = Path(REQUESTED)
        graph.source_profile = SourceProfile.READONLY_BYTES
        graph.trace_authored_origins = False
        graph.files = {ENTRY: (ENTRY, SOURCE.encode('utf-8')),
            ENTRY.parent/'a.vive': (ENTRY.parent/'deps/z.vive', HELPER_A),
            ENTRY.parent/'b.vive': (ENTRY.parent/'deps/b.vive', HELPER_B)}
        root = SimpleNamespace(path=ENTRY, text=SOURCE)
        interface = deepcopy(INTERFACE if interface is None else interface)
        snapshot = SnapshotObservation(PROVIDER, PROVIDER_ENTRY, tuple(sources), canonical(interface))
        closure = SourceClosure(Path(PROVIDER), PROVIDER_ENTRY, tuple(sources), 'source-revision-unused-here')
        # No capture/memfd/ELF is simulated; query must never be used by factory.
        session = SealedQuery(-1, (0, 0, 0), 'unselected-test-artifact', 'unselected-test-record')
        provider = CustodyProvider(closure, snapshot, session, ENTRY.parent, (33554432, 65536, 120))
        return resource_edit._InspectionObservation(graph=graph, root=root, provider=provider,
            reply=dict(validation='surface-check-passed'), checked_source_profile='control')

    def build(self, inspection=None, request=None, producer=None):
        inspection = self.inspection if inspection is None else inspection
        # Synthetic owned Git results for this pure join corpus. Acquisition is
        # tested separately; the independent expected descriptor stays unchanged.
        interface = canonical(inspection.provider.interface)
        objects = dependencies.DependencyObjects(
            tuple((str(logical), str(actual), raw, object_blob(raw))
                  for logical, (actual, raw) in inspection.graph.files.items()),
            tuple((name, text.encode('utf-8'), object_blob(text.encode('utf-8')))
                  for name, text in inspection.provider.sources),
            (interface, object_blob(interface)))
        # This component is pure over the owned capture: even path resolution
        # would silently replace its recorded alias association with live state.
        with patch.object(Path, 'resolve', side_effect=AssertionError('unexpected live path resolution')), \
             patch.object(Path, 'open', side_effect=AssertionError('unexpected file read')), \
             patch('os.open', side_effect=AssertionError('unexpected file open')):
            return dependencies.expected_dependencies(inspection,
                self.request if request is None else request,
                producer=self.producer if producer is None else producer, objects=objects)

    def refused(self, reason, **kwargs):
        with self.assertRaises(dependencies.DependencyError) as caught:
            self.build(**kwargs)
        self.assertEqual(caught.exception.reason, reason)

    def expected(self):
        interface = canonical(INTERFACE)
        return dict(kind='internal-captured-scope-origins-dependencies/1', public_revision=False,
            capture=deepcopy(self.producer['capture']),
            source=dict(requested=REQUESTED, canonical_entry=str(ENTRY), files=[
                file_row(ENTRY, ENTRY, SOURCE.encode('utf-8')),
                file_row(ENTRY.parent/'a.vive', ENTRY.parent/'deps/z.vive', HELPER_A),
                file_row(ENTRY.parent/'b.vive', ENTRY.parent/'deps/b.vive', HELPER_B)]),
            provider=dict(requested=PROVIDER, canonical_entry=PROVIDER_ENTRY,
                files=[dict(canonical=path, bytes=len(text.encode('utf-8')), blob=object_blob(text.encode('utf-8')))
                       for path,text in PROVIDER_SOURCES], interface_blob=object_blob(interface), interface_bytes=len(interface)),
            query={**QUERY, 'requested_artifact':'/selected/query.elf', 'requested_build_record':'/selected/build-record.json'},
            selection=deepcopy(SELECTION), source_profile='readonly-bytes',
            source_graph_limits=dict(modules=32, bytes=262144, depth=16, per_file_bytes=65536),
            limits=deepcopy(LIMITS), anchor=str(ENTRY.parent),
            origins=dict(kind='internal-scope-origins/1', trace_authored_origins=True,
                parse_source_name='client.vive', checked_source_profile='control'), trust=TRUST)

    def test_complete_expected_value_aliases_and_distinct_profiles(self):
        actual = self.build().value
        self.assertEqual(actual, self.expected())
        self.assertEqual(actual['source_profile'], 'readonly-bytes')
        self.assertEqual(actual['origins']['checked_source_profile'], 'control')
        self.assertNotEqual(actual['source']['requested'], actual['source']['canonical_entry'])
        self.assertNotEqual(actual['provider']['requested'], actual['provider']['canonical_entry'])

    def test_exact_source_bytes_and_order_not_sorted_canonical_names(self):
        expected = self.expected(); self.assertEqual(self.build().value['source'], expected['source'])
        first, a, b = self.inspection.graph.files.items()
        self.inspection.graph.files = dict((first, b, a))
        expected['source']['files'][1:] = list(reversed(expected['source']['files'][1:]))
        self.assertEqual(self.build().value, expected)
        self.assertEqual(expected['source']['files'][0]['bytes'], len(SOURCE.encode('utf-8')))
        self.assertNotEqual(object_blob(SOURCE.encode('utf-8')), object_blob(SOURCE.replace('\r\n', '\n').encode('utf-8')))

    def test_complete_interface_unknown_fields_types_and_order(self):
        original = self.build().value['provider']
        variants = []
        flag = deepcopy(INTERFACE); flag['future']['flag'] = 1; variants.append(flag)
        order = deepcopy(INTERFACE); order['procedures'].reverse(); variants.append(order)
        unused = deepcopy(INTERFACE); unused['procedures'].pop(); variants.append(unused)
        unknown = deepcopy(INTERFACE); unknown['future']['ordered'].reverse(); variants.append(unknown)
        for interface in variants:
            with self.subTest(interface=interface):
                actual = self.build(inspection=self.observation(interface)).value['provider']
                raw = canonical(interface)
                self.assertEqual((actual['interface_blob'], actual['interface_bytes']), (object_blob(raw), len(raw)))
                self.assertNotEqual(actual['interface_blob'], original['interface_blob'])
                self.assertEqual(actual['files'], original['files'])

    def test_provider_entire_ordered_closure_preserved(self):
        sources = (PROVIDER_SOURCES[0], ('/observed/core/unused.vive', '# unused retained source\n'), PROVIDER_SOURCES[1])
        actual = self.build(inspection=self.observation(sources=sources)).value['provider']['files']
        self.assertEqual([row['canonical'] for row in actual], [row[0] for row in sources])
        self.assertEqual(actual[1]['blob'], object_blob(b'# unused retained source\n'))

    def test_inputs_and_return_values_cannot_rewrite_frozen_expectation(self):
        expectation = self.build(); expected = self.expected()
        self.request['selection']['head_span'][0] = 99
        self.producer['capture']['objects'][0][1] = 'changed'
        self.producer['limits']['max_bindings'] = 0
        self.inspection.graph.files[ENTRY] = (ENTRY, b'different source')
        self.inspection.checked_source_profile = 'readonly-bytes'
        self.assertEqual(expectation.value, expected)
        returned = expectation.value; returned['capture']['objects'].clear()
        returned['source']['files'][0]['blob'] = 'mutated'
        returned['selection']['head_span'].clear()
        self.assertEqual(expectation.value, expected)
        with self.assertRaises((AttributeError, FrozenInstanceError)):
            expectation.value = {}

    def test_failed_source_check_has_no_dependency_expectation(self):
        for value in ('surface-check-failed', None, True):
            with self.subTest(value=value):
                self.inspection.reply['validation'] = value; self.refused('source-check')

    def test_actual_checked_profile_required(self):
        for value in (None, False, 0, 'inferred-profile', SourceProfile.CONTROL):
            with self.subTest(value=value):
                self.inspection.checked_source_profile = value; self.refused('checked-profile')

    def test_ordinary_graph_must_remain_untraced(self):
        for value in (True, 0, None):
            with self.subTest(value=value):
                self.inspection.graph.trace_authored_origins = value; self.refused('ordinary-source-graph')

    def test_request_exact_schema_and_scalar_types(self):
        variants = []
        extra = deepcopy(self.request); extra['limits'] = {}; variants.append(extra)
        missing = deepcopy(self.request); del missing['selection']; variants.append(missing)
        schema = deepcopy(self.request); schema['schema'] = 'offered-worker/1'; variants.append(schema)
        path = deepcopy(self.request); path['artifact'] = False; variants.append(path)
        selection = deepcopy(self.request); selection['selection']['function'] = True; variants.append(selection)
        for offered in variants:
            with self.subTest(offered=offered):self.refused('request', request=offered)

    def test_source_request_must_match_owned_spelling_not_same_target_claim(self):
        request = deepcopy(self.request); request['source'] = str(ENTRY)
        self.refused('source-request', request=request)

    def test_provider_request_must_match_owned_spelling(self):
        request = deepcopy(self.request); request['provider'] = PROVIDER_ENTRY
        self.refused('provider-request', request=request)

    def test_root_row_and_exact_root_text_must_agree(self):
        original = self.inspection.graph.files.pop(ENTRY)
        self.refused('source-root')
        self.inspection.graph.files = {ENTRY:(ENTRY, b'wrong same-path source'), **self.inspection.graph.files}
        self.refused('source-root-bytes')
        self.inspection.graph.files[ENTRY] = original
        self.assertEqual(self.build().value, self.expected())

    def test_producer_top_level_is_closed_and_query_paths_are_not_offered(self):
        extra = deepcopy(self.producer); extra['public_basis'] = True
        with self.assertRaises(dependencies.DependencyError):self.build(producer=extra)
        query = deepcopy(self.producer); query['query']['requested_artifact'] = '/offered/tool'
        with self.assertRaises(dependencies.DependencyError):self.build(producer=query)
        query = deepcopy(self.producer); query['query']['checked_queries'] = True
        with self.assertRaises(dependencies.DependencyError):self.build(producer=query)


if __name__ == '__main__':
    unittest.main()
