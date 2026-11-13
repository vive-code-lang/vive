"""Source/synthetic Count x Bytes checks; no Core/query/runtime qualification.

Root must freeze the independent assessment cases at PACKET before running.
The Core interface comes from the existing helper-window component fixture.
"""
from dataclasses import replace
import json
from pathlib import Path
from types import SimpleNamespace
import unittest

from surface.compiler import count_iteration as counts
from surface.compiler.model import Diagnostic, HostType, Node, ResultType, SumType, Token
from surface.compiler.parser import Parser
from surface.compiler.pattern_bindings import nodes
from surface.compiler.profiles import SourceProfile
from surface.compiler.frontend import Checked, Emitter
from surface.compiler.shared import emit_shared
from surface.tests.component.test_helper_windows import checked as checked_bytes
from surface.tests.unit.test_count_iteration import source_group, host_library

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/count-iteration/bytes/cases.json'
ADOPTION = ROOT / 'surface/tests/count-iteration/bytes/adoption.json'
OLD = ROOT / 'surface/tests/count-iteration'
NORMAL = SourceProfile.READONLY_BYTES


def parsed_group(text):
    parser = Parser(text, experimental_byte_views=True)
    _, domains, functions = parser.parse()
    return counts.parsed_group(functions, domains, parser)


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('frozen source edit must match exactly once: ' + old)
    return text.replace(old, new)


def with_unused(group, *, annotations=None, result='Bool', body=None, lexical=None):
    functions = dict(group.functions)
    functions['unused_control'] = SimpleNamespace(annotations=annotations or {},
        result=result, body=[] if body is None else body, lexical=lexical)
    return replace(group, functions=functions)


class CountBytes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.packet = json.loads(PACKET.read_text())
        cls.programs = {row['id']: row for row in cls.packet['use_programs']}
        cls.sources = {name: cls.packet['prefix'] + row['body']
                       for name, row in cls.programs.items()}

    def refused(self, code, operation):
        with self.assertRaises(Diagnostic) as caught:
            operation()
        self.assertEqual(caught.exception.code, code)

    def test_complete_parsed_group_selects_owner_free_false(self):
        group = parsed_group(self.sources['U01'])
        self.assertIsNotNone(group.public)
        self.assertEqual(group.imports, frozenset())
        self.assertEqual(group.projections, ())
        self.assertIs(counts.preflight(iter([group]), NORMAL), False)
        # The count and a valid unused view need not occupy the same function.
        old = json.loads((OLD / 'rejections.json').read_text())
        row = next(r for r in old['cases'] if r['id'] == 'builtin-Bytes-unused-helper')
        unused = parsed_group(row['files']['source.vive'])
        self.assertIs(counts.preflight([unused], NORMAL), False)

    def test_missing_authority_imports_projection_resource_and_other_group_refuse(self):
        group = parsed_group(self.sources['U01'])
        variants = [(field, replace(group, **{field: None}))
                    for field in ('public', 'imports', 'projections')]
        variants += [('import', replace(group, imports=frozenset({'unused'}))),
                     ('projection', replace(group, projections=('raw unused projection',))),
                     ('resource', replace(group, resources={'Held': Token('finish', 1, 1)},
                                          declared=group.declared | {'Held'}))]
        for name, candidate in variants:
            with self.subTest(neighbor=name):
                self.refused('S_VIEW', lambda: counts.preflight([candidate], NORMAL))
        legacy = (group.functions, group.sums, group.resources, group.declared)
        self.refused('S_VIEW', lambda: counts.preflight([legacy], NORMAL))
        self.refused('S_VIEW', lambda: counts.preflight([group, group], NORMAL))

    def test_unused_host_positions_refuse_before_provider_work(self):
        group = parsed_group(self.sources['U01'])
        host = HostType('Order')
        variants = [with_unused(group, annotations={'input': host}),
                    with_unused(group, result=host),
                    with_unused(group, annotations={'input': SumType('Nested', (('Here', (host,)),))}),
                    with_unused(group, result=SumType('NestedResult', (('Here', (host,)),))),
                    with_unused(group, body=[Node('bind', Token('saved', 1, 1), value=host)])]
        nested = dict(group.sums)
        nested['HostBox'] = SumType('HostBox', (('Here', (host,)),))
        variants.append(replace(group, sums=nested))
        for i, candidate in enumerate(variants):
            with self.subTest(host_position=i):
                self.refused('S_VIEW', lambda: counts.preflight([candidate], NORMAL))

    def test_unused_nonparameter_byte_and_word_carriers_refuse_with_real_authority(self):
        group = parsed_group(self.sources['U01'])
        additions = [
            'unused(view root:Bytes)->Bytes{return root;}',
            'sum Box { Saved(Bytes) }',
            'unused(view root:Bytes)->Bool{saved:Bytes:=root;return true;}',
            'unused(view root:Words)->Bool{return true;}',
            'unused()->Words{return 0;}',
            'sum WordBox { Saved(Words) }',
            'unused()->Bool{saved:Words:=0;return true;}',
        ]
        for source in additions:
            with self.subTest(source=source):
                complete = parsed_group(self.sources['U01'] + source + '\n')
                self.refused('S_VIEW', lambda: counts.preflight([complete], NORMAL))
        for name in ('Bytes', 'Words'):
            nested = with_unused(group, annotations={'value': ResultType(name, 'Count')})
            self.refused('S_VIEW', lambda: counts.preflight([nested], NORMAL))
            nested = with_unused(group, result=ResultType(name, 'Count'))
            self.refused('S_VIEW', lambda: counts.preflight([nested], NORMAL))

    def test_preflight_priority_and_no_loop_behavior_are_preserved(self):
        group = parsed_group(self.sources['U01'])
        marker = Node('failure_scope', Token('using', 1, 1))
        marked = with_unused(group, body=[marker])
        pending = replace(marked, resources={'Pending': None}, declared=group.declared | {'Pending'})
        operation = with_unused(group, lexical='unexpanded lexical unit')
        # Even all earlier-invalid combinations must retain the prior priority.
        for candidate in (group, marked, pending, operation):
            self.refused('S_UNSUPPORTED', lambda: counts.preflight([candidate], SourceProfile.CONTROL))
        self.refused('S_SCOPE', lambda: counts.preflight([marked], NORMAL))
        self.refused('S_OPERATION', lambda: counts.preflight([pending], NORMAL))
        self.refused('S_OPERATION', lambda: counts.preflight([operation], NORMAL))
        no_loop = parsed_group(self.packet['prefix'] +
                               'pub run(view input:Bytes,n:Count)->Reply{return Ok(0);}')
        no_loop = replace(no_loop, resources={'Pending': None}, public=None)
        self.assertIsNone(counts.preflight([no_loop], SourceProfile.CONTROL))

    def test_four_source_programs_preserve_semantic_apis_and_both_emit_routes(self):
        self.assertEqual(set(self.programs), {'U01', 'U02', 'U03', 'U04'})
        histories = [(name, row['id']) for name, program in self.programs.items()
                     for row in program['observations']]
        self.assertEqual(len(histories), 7)
        self.assertEqual(len(set(histories)), 7)
        for name, row in self.programs.items():
            with self.subTest(program=name):
                value = checked_bytes(self.sources[name])
                self.assertTrue(value._ownership_validated)
                self.assertIs(value.count_resource_profile, False)
                self.assertEqual(value.api('run')['profile'], row['proposed']['selected_api_profile'])
                # An independently simple body checks only the declared API.
                # This is not a semantic while control or runtime oracle.
                header = row['body'].split('{', 1)[0]
                contract = checked_bytes(self.packet['prefix'] + header + '{return Ok(0);}\n')
                self.assertEqual(value.api(), contract.api())
                self.assertEqual(value.api('run'), contract.api('run'))
                self.assertEqual(len(value.count_loops), 1)
                self.assertEqual(value.count_loops[0].binding.type.root().name, 'Count')
                for strategy in ('inline', 'shared'):
                    with self.subTest(strategy=strategy):
                        core, mapping = (Emitter(value).program_export('run') if strategy == 'inline'
                                         else emit_shared(value, 'run'))
                        self.assertTrue(core)
                        self.assertTrue(mapping)

    def test_endpoint_assignment_and_inner_shadow_use_exact_binding_identities(self):
        capture = checked_bytes(self.sources['U02'])
        loop = capture.count_loops[0]
        assigned = [node.binding for node in nodes(capture.functions['run'].body)
                    if node.kind == 'assign' and node.token.text == 'n']
        self.assertEqual(len(assigned), 1)
        self.assertIs(assigned[0], loop.children[0].binding)
        self.assertIsNot(assigned[0], loop.binding)
        self.assertTrue(any(binding is loop.binding for binding in capture.count_indices))
        self.assertFalse(any(binding is assigned[0] for binding in capture.count_indices))
        shadow = checked_bytes(self.sources['U03'])
        index = shadow.count_loops[0].binding
        syntax = list(nodes(shadow.functions['run'].body))
        local = [node.binding for node in syntax if node.kind == 'bind' and node.token.text == 'i']
        writes = [node.binding for node in syntax if node.kind == 'assign' and node.token.text == 'i']
        self.assertEqual(len(local), 1)
        self.assertEqual(len(writes), 1)
        self.assertIsNot(local[0], index)
        self.assertIs(writes[0], local[0])
        self.assertFalse(any(binding is local[0] for binding in shadow.count_indices))
        reads = [node.binding for node in syntax if node.kind == 'name' and node.token.text == 'i']
        self.assertTrue(any(binding is index for binding in reads))
        self.assertTrue(any(binding is local[0] for binding in reads))

    def test_ten_exact_refusal_recipes(self):
        self.assertEqual([row['id'] for row in self.packet['refusals']],
                         ['R%02d' % i for i in range(1, 11)])
        for row in self.packet['refusals']:
            source = self.sources[row['base']]
            if 'replace' in row:
                source = replace_once(source, **row['replace'])
            source += row.get('append', '')
            with self.subTest(refusal=row['id']):
                if row['id']=='R04':
                    adoption=json.loads((ROOT/'surface/tests/libraries/byte-reborrows/ADOPTION.json').read_text())
                    adopted=next(r for r in adoption['cases'] if r['id']=='CountBytes-R04')
                    self.assertEqual(source,adopted['source']);self.assertEqual(row['proposed']['code'],adopted['historical_code'])
                    self.assertEqual(checked_bytes(source).api('run')['profile'],'scalar-0-readonly-bytes')
                else:self.refused(row['proposed']['code'], lambda: checked_bytes(source))

    def test_zero_trip_duplicate_index_and_recursion_stay_refused(self):
        source = replace_once(self.sources['U01'], 'for i in 0..n {',
                              'for i in 0..Count(0) { i:Count:=0;')
        self.refused('S_DUPLICATE', lambda: checked_bytes(source))
        source = self.sources['U01'] + 'unused(n:Count)->Count{return unused(n);}\n'
        self.refused('S_UNSUPPORTED', lambda: checked_bytes(source))

    def test_record_while_api_preserved_without_duplicating_sixteen_goldens(self):
        base = ROOT / self.packet['record_client_reuse']['source_base']
        original = base.read_text()
        source = original
        for edit in self.packet['record_client_reuse']['edits_each_exactly_once']:
            source = replace_once(source, **edit)
        before, after = checked_bytes(original), checked_bytes(source)
        self.assertIs(after.count_resource_profile, False)
        self.assertEqual(before.api(), after.api())
        for entry in ('run', 'probe'):
            self.assertEqual(before.api(entry), after.api(entry))
        # This checks interfaces only. B01-B16 execution belongs to the runtime
        # producer; expected outputs are not copied/generated in this module.

    def test_explicit_historical_adoption_and_unchanged_import_neighbors(self):
        original = json.loads((OLD / 'rejections.json').read_text())
        self.assertEqual(len(original['cases']), 35)
        adoption = json.loads(ADOPTION.read_text())
        self.assertEqual(len(adoption['cases']), 1)
        selected = adoption['cases'][0]
        self.assertEqual(selected['packet'], 'surface/tests/count-iteration/rejections.json')
        self.assertEqual(selected['id'], 'builtin-Bytes-unused-helper')
        row = next(row for row in original['cases'] if row['id'] == selected['id'])
        self.assertEqual(selected['historical'], row['expected'])
        self.assertEqual(selected['normal'], {'status': 'checked'})
        self.assertEqual(selected['raw_CONTROL'], {'status': 'rejected', 'code': 'S_UNSUPPORTED'})
        value = source_group(row['files'])
        self.assertIs(value.count_resource_profile, False)
        self.assertEqual(value.api('run')['profile'], 'scalar-0')
        self.refused('S_UNSUPPORTED', lambda: source_group(row['files'], profile=SourceProfile.CONTROL))
        for name in self.packet['historical_adoption']['preserve_S_VIEW']:
            row = next(row for row in original['cases'] if row['id'] == name)
            with self.subTest(historical=name):
                self.assertEqual(row['expected'], {'status': 'rejected', 'code': 'S_VIEW'})
                if name == 'builtin-Words-unused-helper':
                    # #399 explicitly adopts this old normal-only refusal.
                    source_group(row['files'])
                    self.refused('S_UNSUPPORTED', lambda: source_group(
                        row['files'], profile=SourceProfile.CONTROL))
                else:
                    self.refused('S_VIEW', lambda: source_group(row['files']))

    def test_existing_scalar_host_nominal_and_resource_profiles_remain(self):
        packet = json.loads((OLD / 'cases.json').read_text())
        scalar = Checked((OLD / 'program.vive').read_text(), source_profile=NORMAL)
        self.assertIs(scalar.count_resource_profile, False)
        self.assertEqual(scalar.api(), packet['public_contract']['full_legacy_API'])
        nominal = next(row for row in packet['additional_programs'] if row['id'] == 'nominal-Bytes-Words')
        self.assertEqual(source_group(nominal['files']).api(), source_group(nominal['control_files']).api())
        host = packet['host_diagnostic']
        self.assertEqual(source_group(host['files'], host_library()).api(),
                         source_group(host['control_files'], host_library()).api())
        owner = ROOT / 'surface/tests/resources/count-iteration/legacy/candidate.vive'
        self.assertIs(counts.preflight([parsed_group(owner.read_text())], NORMAL), True)


if __name__ == '__main__':
    unittest.main()
