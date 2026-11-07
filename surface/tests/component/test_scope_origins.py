"""Internal Source-only origins against the frozen manual packet.

Matched retained Reader declaration metadata is not a live provider/Core check.
Every subprocess/projection query is denied; emitted Core/maps are compared as
complete products, without running Core, C, a target or a captured tool.
"""
from copy import deepcopy
from dataclasses import replace
import builtins
import gzip
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.authored_sites import AuthoredIndexError, index_authored, index_scope_origins
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.custody_facts import CustodyUnavailable, collect_entry
from surface.compiler.failure_scopes import _Parsed, _Parser, check_parsed, probe, walk
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import Graph, load
from surface.compiler.scope_origins import Ledger
from surface.compiler.shared import emit_shared

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/context/scope-origins'
ORACLE = json.loads((PACKET / 'oracle.json').read_text())


class _SourceFixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        receipt = json.loads(gzip.decompress((ROOT /
            'docs/research/results/surface-count-resource/prerequisites.json.gz').read_bytes()))
        cls.reader = json.loads(next(row['stdout'] for row in receipt['commands']
            if row['label'] == 'legacy-provider-snapshot'))['interface']

    def setUp(self):
        for name in ('subprocess.Popen', 'surface.compiler.core_interface.read_projection'):
            guard = patch(name, side_effect=AssertionError('Source-only test launched a process/provider'))
            guard.start()
            self.addCleanup(guard.stop)

    def library(self):
        return CoreLibrary(ROOT / 'surface/tests/pattern-in-scope/provider.vive', deepcopy(self.reader))

    def source(self, fixture='before'):
        return (PACKET / ORACLE['fixtures'][fixture]['source_file']).read_text()

    def checked(self, fixture='before', *, trace=True, engine='probe', source=None):
        row = ORACLE['fixtures'][fixture]
        source = self.source(fixture) if source is None else source
        if engine == 'probe':
            return probe(source, self.library(), source_name=row['file'], trace_authored_origins=trace)
        if engine == 'check_parsed':
            parser = _Parser(source, source_name=row['file'])
            module, domains, functions = parser.parse()
            return check_parsed(source, self.library(), _Parsed(parser, module, domains, functions),
                                tokens=parser.tokens, trace_authored_origins=trace)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / row['file']
            path.write_text(source)
            if engine == 'graph':
                graph = Graph(path, trace_authored_origins=trace)
                entry = graph.read(graph.entry, parser_token())
                return graph.check(entry, self.library())
            return load(path, self.library(), trace_authored_origins=trace)

    def json_equal(self, left, right):
        self.assertEqual(json.dumps(left, sort_keys=True), json.dumps(right, sort_keys=True))


class ScopeOriginProducer(_SourceFixture):
    def test_all_four_sources_admit_with_complete_products_unchanged(self):
        # Includes the two previously admission-unrun additive sources. Source
        # admission here does not qualify their provider/native behavior.
        for fixture in ORACLE['fixtures']:
            for engine in ('probe', 'load', 'graph', 'check_parsed'):
                with self.subTest(fixture=fixture, engine=engine):
                    ordinary = self.checked(fixture, trace=False, engine=engine)
                    traced = self.checked(fixture, trace=True, engine=engine)
                    self.assertIs(traced._ownership_validated, True)
                    self.assertIsInstance(traced._scope_origin_ledger, Ledger)
                    self.assertFalse(hasattr(ordinary, '_scope_origin_ledger'))
                    self.json_equal(ordinary.api(), traced.api())
                    for name, function in ordinary.functions.items():
                        if function.body is None or not function.public:
                            continue
                        self.assertEqual(Emitter(ordinary).program_export(name), Emitter(traced).program_export(name))
                        self.assertEqual(emit_shared(ordinary, name), emit_shared(traced, name))

    def test_default_off_does_not_import_or_construct_ledger(self):
        original_import = builtins.__import__
        def guarded(name, *args, **kwargs):
            if name == 'scope_origins' or name.endswith('.scope_origins'):
                raise AssertionError('default path imported an origin ledger')
            return original_import(name, *args, **kwargs)
        with patch('builtins.__import__', side_effect=guarded), patch(
                'surface.compiler.scope_origins.Builder', side_effect=AssertionError('default constructed a ledger')):
            for engine in ('probe', 'load', 'graph', 'check_parsed'):
                checked = self.checked(trace=False, engine=engine)
                self.assertFalse(hasattr(checked, '_scope_origin_ledger'))
                self.assertFalse(any(hasattr(n, '_scope_origin') for f in checked.functions.values() for n in walk(f.body)))

    def test_exact_bool_and_no_caller_trace_authority(self):
        for engine in ('probe', 'load', 'graph', 'check_parsed'):
            for value in (None, 0, 1, 'true', [], object()):
                with self.subTest(engine=engine, value=repr(value)), self.assertRaises(ValueError):
                    self.checked(trace=value, engine=engine)
        for api, args in ((probe, (self.source(),)), (load, ('unused.vive',)), (Graph, ('unused.vive',))):
            with self.assertRaises(TypeError):
                api(*args, origins=object())

    def test_normal_diagnostics_precede_origin_availability(self):
        invalids = (self.source().replace('Err(work_code)', 'Err(missing)'),
                    'module outside; pub run() -> Bool { return absent; }',
                    self.source().replace('Ok(v) :=', 'Ok(a,b) :='))
        for source in invalids:
            for engine in ('probe', 'load'):
                errors = []
                for trace in (False, True):
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked(source=source, trace=trace, engine=engine)
                    error = caught.exception
                    errors.append((error.code, str(error), error.token.line, error.token.column))
                self.assertEqual(*errors)


def parser_token():
    from surface.compiler.model import Token
    return Token('', 1, 1)


class ScopeOriginIndex(_SourceFixture):
    def index(self, checked, fixture='before', source=None, source_name=None):
        return index_scope_origins(self.source(fixture) if source is None else source, checked,
            source_name=source_name or ORACLE['fixtures'][fixture]['file'])

    def refusal(self, reason, action):
        with self.assertRaises(AuthoredIndexError) as caught:
            action()
        self.assertEqual(caught.exception.reason, reason)

    def test_accepted_deep_source_and_existing_overflow_keep_their_boundaries(self):
        source = (ROOT / 'surface/tests/pattern-in-scope/sources/pattern/keep.vive').read_text()
        marker = '  using keep h := open_reader();\n'
        for count in (625, 626):
            prefix = ''.join('  p%d := read_reader(h)?;\n' % n for n in range(count))
            candidate = source.replace(marker, marker + prefix, 1)
            if count == 626:
                diagnostics = []
                for trace in (False, True):
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked(source=candidate, trace=trace)
                    diagnostics.append(caught.exception.record())
                self.assertEqual(*diagnostics)
                self.assertEqual(diagnostics[0]['code'], 'S_LIMIT')
                self.assertEqual((diagnostics[0]['line'], diagnostics[0]['column']), (646, 24))
                continue
            checked = self.checked(source=candidate)
            self.assertEqual(checked.failure_scope_report['expanded_syntax_nodes'], 8184)
            self.assertIs(checked._ownership_validated, True)
            self.assertIsInstance(checked._scope_origin_ledger, Ledger)
            index = index_scope_origins(candidate, checked, source_name='source.vive')
            index.require_current(checked)
            site = next(s for s in index.statements if s.function.name == 'run' and s.ordinal == 0)
            collect_entry(checked, index, site)
            checked.single_owner_functions = ()
            with self.assertRaises(AuthoredIndexError) as caught:
                index.require_current(checked)
            self.assertEqual(caught.exception.reason, 'stale-model')

    def test_all_29_literal_facts_and_exact_visibility_and_inventory(self):
        count = 0
        for fixture, expected in ORACLE['fixtures'].items():
            checked = self.checked(fixture)
            index = self.index(checked, fixture)
            self.assertEqual({row.name: index.function_ref(fn) for _, fn in checked._scope_origin_ledger.function_resolutions
                              for row in checked._scope_origin_ledger.functions if row.ordinal == fn._scope_function}, expected['functions'])
            self.assertEqual(len(index.bindings), len(expected['bindings']))
            self.assertEqual(len(index.statements), len(expected['statements']))
            for site in index.bindings:
                ref = index.binding_ref(site.binding)
                self.assertIn(ref, expected['bindings'].values())
            for site in index.statements:
                self.assertIn(index.statement_ref(site.function, site.node), expected['statements'].values())
            for row in ORACLE['positives']:
                if row['fixture'] != fixture:
                    continue
                with self.subTest(record=row['id']):
                    selection = row['selection']
                    site = index.select(selection['function_ordinal'], selection['function_span'],
                                        selection['statement_ordinal'], selection['head_span'])
                    self.json_equal(collect_entry(checked, index, site), row['expected'])
                    self.json_equal({name: index.binding_ref(binding) for name, binding in
                        index.visible_bindings(site.function, site.node).items()}, row['expected_visible'])
                    count += 1
        self.assertEqual(count, 29)

    def test_default_index_and_missing_trace_keep_ambiguous_origin(self):
        for fixture in ('before', 'after'):
            for trace in (False, True):
                checked = self.checked(fixture, trace=trace)
                self.refusal('ambiguous-origin', lambda: index_authored(self.source(fixture), checked,
                    source_name=ORACLE['fixtures'][fixture]['file']))
                if not trace:
                    self.refusal('ambiguous-origin', lambda: self.index(checked, fixture))

    def test_source_label_and_content_are_exact_and_index_cannot_be_reused(self):
        checked = self.checked()
        index = self.index(checked)
        self.refusal('source-mismatch', lambda: self.index(checked, source=self.source('after')))
        self.refusal('source-mismatch', lambda: self.index(checked, source_name='/tmp/source.vive'))
        self.refusal('stale-model', lambda: index.require_current(self.checked('after')))

    def test_lost_duplicate_and_cross_function_node_transfers_refuse(self):
        for fault in ('lost', 'duplicate', 'cross-function'):
            with self.subTest(fault=fault):
                checked = self.checked()
                ledger = checked._scope_origin_ledger
                nodes = [node for fi, node, mark in ledger.nodes if fi == 3 and mark.entry is not None]
                if fault == 'lost':
                    del nodes[2]._scope_origin
                elif fault == 'duplicate':
                    nodes[3]._scope_origin = nodes[2]._scope_origin
                else:
                    nodes[2]._scope_origin = next(mark for fi, _, mark in ledger.nodes if fi == 4 and mark.entry is not None)
                self.refusal('correspondence', lambda: self.index(checked))

    def test_ledger_rejects_actual_prepared_and_foreign_final_binding_resolutions(self):
        from surface.compiler.failure_scopes import _Expand
        original_collect = _Expand.collect
        for fault in ('foreign', 'prepared'):
            prepared = []
            def capture(expansion, checked):
                original_collect(expansion, checked)
                prepared.extend(expansion.marked)
            with patch.object(_Expand, 'collect', new=capture):
                checked = self.checked()
            ledger = checked._scope_origin_ledger
            resolutions = list(ledger.resolutions)
            key, owner = next((key, binding) for key, binding in resolutions
                              if ledger.declarations[key].function == 3 and ledger.declarations[key].name == 'h')
            wrong = (prepared[0] if fault == 'prepared' else next(binding for key, binding in resolutions
                if ledger.declarations[key].function == 4 and ledger.declarations[key].name == 'h'))
            self.assertIsNot(owner, wrong)
            resolutions = tuple((k, wrong if k == key else b) for k, b in resolutions)
            checked._scope_origin_ledger = replace(ledger, resolutions=resolutions)
            self.refusal('correspondence', lambda: self.index(checked))

    def test_missing_raw_clone_transfer_preserves_ordinary_success_without_partial_origins(self):
        from surface.compiler.pattern_bindings import raw_clone
        dropped = []
        def lose_origin(value):
            copy = raw_clone(value)
            for node in walk(copy):
                mark = getattr(node, '_scope_origin', None)
                if mark is not None and mark.function == 3 and mark.entry == 2:
                    del node._scope_origin
                    dropped.append(True)
            return copy
        with patch('surface.compiler.pattern_bindings.raw_clone', side_effect=lose_origin):
            checked = self.checked()
        self.assertTrue(dropped)
        self.assertIs(checked._ownership_validated, True)
        self.refusal('correspondence', lambda: self.index(checked))

    def test_direct_parsed_without_actual_parse_descriptor_has_no_origin_authority(self):
        source = self.source()
        parser = _Parser(source, source_name='source.vive')
        module, domains, functions = parser.parse()
        parsed = _Parsed(parser, module, domains, functions)
        del parsed._scope_parse_identity
        checked = check_parsed(source, self.library(), parsed, tokens=parser.tokens, trace_authored_origins=True)
        self.assertIs(checked._ownership_validated, True)
        self.refusal('profile', lambda: self.index(checked))

    def test_other_equal_text_parse_descriptor_cannot_supply_correspondence(self):
        source = self.source()
        first = _Parser(source, source_name='source.vive')
        module, domains, functions = first.parse()
        other = _Parser(source, source_name='source.vive')
        other.parse()
        parsed = _Parsed(first, module, domains, functions)
        parsed._scope_parse_identity = other._scope_parse_identity
        checked = check_parsed(source, self.library(), parsed, tokens=first.tokens, trace_authored_origins=True)
        self.assertIs(checked._ownership_validated, True)
        self.refusal('profile', lambda: self.index(checked))

    def test_boolean_origin_ids_cannot_alias_integer_inventory_keys(self):
        checked = self.checked()
        ledger = checked._scope_origin_ledger
        functions = tuple(replace(row, ordinal=True) if row.ordinal == 1 else row for row in ledger.functions)
        checked._scope_origin_ledger = replace(ledger, functions=functions)
        self.refusal('correspondence', lambda: self.index(checked))
        checked = self.checked()
        node = next(node for fi, node, mark in checked._scope_origin_ledger.nodes if fi == 3 and mark.expected)
        node._scope_origin = replace(node._scope_origin, expected=(True,))
        self.refusal('correspondence', lambda: self.index(checked))

    def test_generated_name_uses_must_resolve_to_exact_final_lexical_bindings(self):
        checked = self.checked()
        ledger = checked._scope_origin_ledger
        node = next(node for fi, node, mark in ledger.nodes
                    if fi == 3 and mark.role == 'acquire-refusal' and node.kind == 'name')
        node.binding = checked.functions['worker'].bindings[0]
        self.refusal('correspondence', lambda: self.index(checked))

    def test_selected_payload_and_new_bind_visibility_cannot_be_forged(self):
        for ordinal, name in ((1, 'v'), (2, 'v'), (3, 'done')):
            checked = self.checked()
            ledger = checked._scope_origin_ledger
            declaration = next(i for i, d in enumerate(ledger.declarations) if d.function == 3 and d.name == name)
            scopes = list(ledger.scopes)
            entry = next(e for e in ledger.entries if e.function == 3 and e.ordinal == ordinal)
            scopes.append((entry.visible, name, declaration))
            entries = tuple(replace(e, visible=len(scopes)-1) if e is entry else e for e in ledger.entries)
            checked._scope_origin_ledger = replace(ledger, entries=entries, scopes=tuple(scopes))
            self.refusal('correspondence', lambda: self.index(checked))

    def test_actual_generated_nodes_with_authored_tokens_have_no_site(self):
        checked = self.checked()
        index = self.index(checked)
        functions = dict(checked._scope_origin_ledger.function_resolutions)
        generated = [(fi, node) for fi, node, mark in checked._scope_origin_ledger.nodes
                     if mark.role in ('cleanup', 'acquire-refusal', 'pattern-discard')]
        self.assertTrue(generated)
        for fi, node in generated:
            self.refusal('correspondence', lambda: index.statement_ref(functions[fi], node))
            self.refusal('correspondence', lambda: collect_entry(checked, index,
                replace(index.statements[0], function=functions[fi], node=node)))

    def test_mutated_ledger_index_checked_and_single_owner_metadata_are_stale(self):
        for fault in ('ledger', 'ledger-row', 'lineage-row', 'malformed-ledger', 'visible', 'label', 'function', 'spelling', 'single-owner', 'domain', 'binding', 'parameters', 'call', 'terminal', 'profile'):
            with self.subTest(fault=fault):
                checked = self.checked()
                index = self.index(checked)
                if fault == 'ledger':
                    object.__setattr__(checked._scope_origin_ledger, 'resolutions', ())
                elif fault == 'ledger-row':
                    object.__setattr__(checked._scope_origin_ledger.declarations[0], 'name', 'changed')
                elif fault == 'lineage-row':
                    object.__setattr__(checked._scope_origin_ledger.nodes[0][2], 'role', 'changed')
                elif fault == 'malformed-ledger':
                    object.__setattr__(checked._scope_origin_ledger, 'bindings', object())
                elif fault == 'visible':
                    index.statements = (replace(index.statements[0], visible=(('forged', checked.functions['worker'].bindings[0]),)), *index.statements[1:])
                elif fault == 'label':
                    index.source_name = 'other.vive'
                elif fault == 'function':
                    index.functions = (replace(index.functions[0], ordinal=99), *index.functions[1:])
                elif fault == 'spelling':
                    index.bindings = (replace(index.bindings[0], authored_name='renamed'), *index.bindings[1:])
                elif fault == 'single-owner':
                    checked.single_owner_functions = ()
                elif fault == 'domain':
                    checked.domains['Code'] = (0, 62)
                elif fault == 'binding':
                    checked.functions['worker'].bindings[0].type.root().name = 'Byte'
                elif fault == 'parameters':
                    checked.functions['worker'].bindings.pop(0)
                elif fault == 'call':
                    checked.externals.pop('read_reader')
                elif fault == 'terminal':
                    checked.resources['Reader'] = None
                elif fault == 'profile':
                    checked.count_resource_profile = True
                self.refusal('stale-model', lambda: index.require_current(checked))

    def test_late_whole_walk_failure_discards_observation(self):
        checked = self.checked()
        index = self.index(checked)
        from surface.compiler.ownership import check_ownership
        def fails_late(*args, **kwargs):
            check_ownership(*args, **kwargs)
            raise RuntimeError('trusted late full-walk fault')
        with patch('surface.compiler.custody_facts.check_ownership', side_effect=fails_late):
            with self.assertRaisesRegex(RuntimeError, 'late full-walk'):
                collect_entry(checked, index, index.statements[0])

    def test_binding_and_walk_budgets_count_actual_returned_refs(self):
        for fixture, ordinal, budget in (('before', 0, 0), ('before', 1, 1), ('shadow', 5, 2)):
            checked = self.checked(fixture)
            index = self.index(checked, fixture)
            site = next(s for s in index.statements if s.function.name in ('worker', 'run') and s.ordinal == ordinal)
            collect_entry(checked, index, site, max_bindings=budget)
            if budget:
                with self.assertRaises(CustodyUnavailable) as caught:
                    collect_entry(checked, index, site, max_bindings=budget-1)
                self.assertEqual(caught.exception.reason, 'unavailable-budget')
            with self.assertRaises(CustodyUnavailable) as caught:
                collect_entry(checked, index, site, max_walk_entries=0)
            self.assertEqual(caught.exception.reason, 'unavailable-budget')
            for keyword, ceiling in (('max_bindings', 32), ('max_walk_entries', 8192)):
                for value in (True, -1, ceiling+1, 1.0):
                    with self.assertRaises(ValueError):
                        collect_entry(checked, index, site, **{keyword: value})

    def test_exact_selectors_refuse_instead_of_guessing(self):
        index = self.index(self.checked())
        for function, span, statement, head in ((True, [11,1,11,7], 0, [12,3,12,8]),
                (3, [11.0,1,11,7], 0, [12,3,12,8]), (3, [11,1,11,7], True, [12,3,12,8]),
                (3, [11,1,11,7], 0, [12,3,12,9])):
            self.refusal('selection', lambda: index.select(function, span, statement, head))

    def test_successful_outside_pilot_source_keeps_admission_but_refuses_origins(self):
        # No provider failure is counted: all these complete ordinary checks pass.
        sources = ('module plain; pub run() -> Bool { return true; }',
                   self.source().replace('using keep h := open_reader();', 'using keep h := open_reader();', 1)
                       .replace('  Ok(v) := read_reader(h) else { return Err(work_code); }',
                                '  match read_reader(h) { Ok(v) => { done := close_reader(h)?; return Ok(v); } Err(c) => { return Err(c); } }')
                       .replace('  done := close_reader(h)?;\n  return Ok(v);\n}', '}', 1))
        for source in sources:
            for engine in ('probe', 'load'):
                checked = self.checked(source=source, engine=engine)
                self.assertIs(checked._ownership_validated, True)
                self.refusal('profile', lambda: self.index(checked, source=source))

    def test_actual_scalar_module_graph_is_outside_pilot_without_lost_admission(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'dep.vive').write_text('module dep; pub value() -> Bool { return true; }')
            source = 'module entry; import dep as d; pub run() -> Bool { return d.value(); }'
            path = root / 'entry.vive'
            path.write_text(source)
            ordinary = load(path)
            checked = load(path, trace_authored_origins=True)
            self.assertIs(checked._ownership_validated, True)
            self.json_equal(checked.api(), ordinary.api())
            self.assertEqual(Emitter(checked).program_export('run'), Emitter(ordinary).program_export('run'))
            self.refusal('profile', lambda: index_scope_origins(source, checked, source_name='entry.vive'))

    def test_resource_nominal_is_structural_instead_of_reader_spelling(self):
        source = self.source().replace('Reader', 'Handle')
        interface = deepcopy(self.reader)
        def rename(value):
            if isinstance(value, dict):
                for key, child in value.items():
                    if child == 'Reader':
                        value[key] = 'Handle'
                    else:
                        rename(child)
            elif isinstance(value, list):
                for child in value:
                    rename(child)
        rename(interface)
        checked = probe(source, CoreLibrary(ROOT / 'surface/tests/pattern-in-scope/provider.vive', interface),
                        source_name='renamed.vive', trace_authored_origins=True)
        index = index_scope_origins(source, checked, source_name='renamed.vive')
        self.assertTrue(any(index.binding_ref(row.binding)['type'] == 'Handle' for row in index.bindings))


if __name__ == '__main__':
    unittest.main()
