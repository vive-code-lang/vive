"""Python Source/synthetic controls; no Core, Reference or native execution."""
from importlib import import_module
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

from surface.compiler import count_iteration as counts
from surface.compiler.checking import Checked
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.model import Binding, Diagnostic, HostType, MAX_NUMERIC, Node, SumType, Token, Type, fail, unify
from surface.compiler.modules import load
from surface.compiler.profiles import SourceProfile

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/count-iteration'
NORMAL = SourceProfile.READONLY_BYTES


def token(text): return Token(text, 3, 5, 'fixture.vive')


def loop(bound=None, body=None):
    return Node('for', token('for'), value=token('i'), children=[
        bound if bound is not None else Node('name', token('n'), value='n'), body or []])


def group(body=(), annotations=None, declared=(), resources=None, result='Bool'):
    fn = SimpleNamespace(body=list(body), annotations=annotations or {}, result=result)
    return ({'unused': fn}, {}, resources or {}, set(declared))


class SmallChecker:
    """Minimal helper caller makes scope/order/type obligations observable."""
    def __init__(self, body=None):
        self.domains = {'N': (0, 4), 'Other': (0, 4), 'Zero': (0, 0)}
        self.functions, self.stored = {}, []
        self.current = SimpleNamespace(bindings=[])
        self.body, self.events = body, []

    def lookup(self, scopes, node):
        for scope in reversed(scopes):
            if node.token.text in scope: return scope[node.token.text]
        fail('S_NAME', 'unknown bound', node.token)

    def expression(self, node, scopes):
        self.events.append('endpoint')
        if node.kind == 'name':
            node.binding = self.lookup(scopes, node)
            unify(node.type, node.binding.type, node.token)

    def statements(self, body, scopes, depth, reuse_scope=False):
        self.events.append('body')
        if self.body: return self.body(self, body, scopes, depth, reuse_scope)
        return True


def source_group(files, library=None, profile=NORMAL):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for name, text in files.items():
            path = root / name; path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text)
        return load(root / 'source.vive', library, source_profile=profile)


def host_library():
    # Retained checked-schema shape as synthetic input, never a fresh Core query.
    fixture = import_module('surface.tests.component.test_ablation_main_receiver')
    return CoreLibrary.for_source(ROOT / 'surface/tests/host-ordering/algorithm/provider.vive', fixture.interface())


class CountIteration(unittest.TestCase):
    def refused(self, code, operation):
        with self.assertRaises(Diagnostic) as caught: operation()
        self.assertEqual(caught.exception.code, code)

    def test_no_loop_leaves_existing_profiles_untouched(self):
        counts.preflight([group([Node('failure_scope', token('using'))],
            annotations={'input': 'Words'}, resources={'Owner': None})], SourceProfile.CONTROL)
        counts.validate(SimpleNamespace())

    def test_graph_preflight_precedence_and_unreachable_modules(self):
        subject = group([loop()])
        failures = [
            ('S_UNSUPPORTED', [subject, group([Node('failure_scope', token('using'))])], SourceProfile.CONTROL),
            # R2 preserves the existing pending-duty exclusion rather than
            # letting a scope marker mask its S_OPERATION diagnosis.
            ('S_OPERATION', [subject, group([Node('failure_scope', token('using'))], resources={'Owner': None})], NORMAL),
            ('S_SCOPE', [subject, group([Node('failure_scope', token('using'))])], NORMAL),
            ('S_OPERATION', [subject, group(annotations={'input': 'Words'}, resources={'Owner': None})], NORMAL),
            ('S_VIEW', [subject, group(annotations={'input': 'Words'})], NORMAL),
        ]
        for code, groups, profile in failures:
            with self.subTest(code=code): self.refused(code, lambda: counts.preflight(iter(groups), profile))

    def test_builtin_identity_is_lexical_and_nested_type_positions_are_seen(self):
        for name in ('Bytes', 'Words'):
            counts.preflight([group([loop()], {'n': name}, declared={name})], NORMAL)
            self.refused('S_VIEW', lambda: counts.preflight([
                group([loop()], {'n': name}, declared={name}), group(annotations={'input': name})], NORMAL))
            self.refused('S_VIEW', lambda: counts.preflight([group([loop()], result=name)], NORMAL))
            self.refused('S_VIEW', lambda: counts.preflight([group([loop(), Node('bind', token('x'), value=name)])], NORMAL))
        nested = Node('match', token('match'), value=[Node('arm', token('Ok'), children=[loop()])])
        self.refused('S_OPERATION', lambda: counts.preflight([group([nested], resources={'Owner': None})], NORMAL))

    def test_endpoint_precedes_index_scope_and_immutability_is_binding_identity(self):
        old = Binding('i', token('i'), Type('N')); outer = {'i': old}
        def body(checked, statements, scopes, depth, reuse):
            self.assertEqual((depth, reuse), (3, True))
            index = scopes[-1]['i']
            self.assertIs(scopes[0]['i'], old); self.assertIsNot(index, old)
            self.assertIn(index, checked.count_indices); self.assertNotIn(old, checked.count_indices)
            copy = Binding('i', token('i'), index.type)
            self.assertNotIn(copy, checked.count_indices)
            return True
        checked = SmallChecker(body); node = loop(Node('name', token('i'), value='i'))
        self.assertFalse(counts.check(checked, node, [outer], 2))
        self.assertEqual(checked.events, ['endpoint', 'body'])
        self.assertIs(node.children[0].binding, old)
        self.assertIs(node.binding.type, node.children[0].type)
        self.assertEqual(outer, {'i': old}); self.assertEqual(checked.stored, [node.children[0]])
        self.assertEqual(checked.count_loops, [node]); counts.validate(checked)

    def test_deferred_body_constraints_and_no_default_or_nominal_coercion(self):
        unknown = Binding('n', token('n'), Type())
        checked = SmallChecker(); node = loop()
        counts.check(checked, node, [{'n': unknown}], 0)
        self.refused('S_INFERENCE', lambda: counts.validate(checked))
        self.assertIsNone(unknown.type.root().name)
        unify(node.binding.type, Type('N'), token('use'))
        counts.validate(checked); self.assertEqual(unknown.type.root().name, 'N')
        self.refused('S_TYPE', lambda: unify(node.binding.type, Type('Other'), token('other')))
        zero = SmallChecker(); z = Binding('n', token('n'), Type('Zero'))
        counts.check(zero, loop(), [{'n': z}], 0); counts.validate(zero)

    def test_invalid_domains_and_zero_trip_body_are_checked(self):
        for name, bounds in [('Positive', (1, 4)), ('BeyondWord', (0, MAX_NUMERIC + 1)), ('Bad', (False, 4))]:
            checked = SmallChecker(); checked.domains[name] = bounds
            counts.check(checked, loop(), [{'n': Binding('n', token('n'), Type(name))}], 0)
            self.refused('S_TYPE', lambda: counts.validate(checked))
        checked = SmallChecker(); counts.check(checked, loop(), [{'n': Binding('n', token('n'), Type('Bool'))}], 0)
        self.refused('S_TYPE', lambda: counts.validate(checked))
        for kind in (HostType('Order'), SumType('Read', (('Err', ()), ('Ok', ('N',))))):
            self.refused('S_TYPE', lambda: counts.check(SmallChecker(), loop(), [{'n': Binding('n', token('n'), Type(kind))}], 0))
        def unknown_body(checked, body, scopes, depth, reuse): fail('S_NAME', 'still checked', token('missing'))
        self.refused('S_NAME', lambda: counts.check(SmallChecker(unknown_body), loop(), [{'n': Binding('n', token('n'), Type('Zero'))}], 0))

    def test_frozen_main_and_while_full_selected_apis(self):
        packet = json.loads((PACKET / 'cases.json').read_text())
        for text in ((PACKET / 'program.vive').read_text(), packet['control']['text']):
            checked = Checked(text, source_profile=NORMAL)
            self.assertEqual(checked.api(), packet['public_contract']['full_legacy_API'])
            for entry, expected in packet['public_contract']['selected_legacy_APIs'].items():
                self.assertEqual(checked.api(entry), expected)

    def test_six_effective_additional_candidate_control_source_groups(self):
        packet = json.loads((PACKET / 'cases.json').read_text())
        correction = json.loads((PACKET / 'corrections.json').read_text())
        self.assertEqual(len(packet['additional_programs']), 6)
        for program in packet['additional_programs']:
            if program['id'] == correction['replace_program_id']:
                program = {**program, 'files': correction['files'], 'control_files': correction['control_files']}
            with self.subTest(program=program['id']):
                candidate = source_group(program['files']); control = source_group(program['control_files'])
                self.assertEqual(candidate.api(), control.api())
                self.assertEqual(candidate.api('run'), control.api('run'))
        for row in correction['division_admission_controls']:
            with self.subTest(division=row['id']):
                # Preserve the old operator-budget forecast; checked division
                # now composes with both existing endpoint forms.
                self.assertEqual(row['expected'], dict(status='rejected', code='S_UNSUPPORTED'))
                checked = source_group(row['files'])
                self.assertEqual(set(checked.api('run')['functions']), {'run'})

    def test_frozen_host_source_with_synthetic_checked_provider(self):
        host = json.loads((PACKET / 'cases.json').read_text())['host_diagnostic']
        candidate = source_group(host['files'], host_library())
        control = source_group(host['control_files'], host_library())
        self.assertEqual(candidate.api(), control.api())
        self.assertEqual(candidate.api('run'), control.api('run'))
        self.assertEqual({r['name'] for r in candidate.host_schemas}, {'Order', 'Condition'})
        self.assertEqual(candidate.count_loops[0].binding.type.root().name, 'Count')

    def test_preserve35_packet_with_explicit_R1_provider_migration(self):
        packet = json.loads((PACKET / 'rejections.json').read_text())
        self.assertEqual(len(packet['cases']), 35)
        for row in packet['cases']:
            library = host_library() if 'host_path' in row.get('provider', {}) else None
            profile = SourceProfile.CONTROL if row.get('actor') else NORMAL
            with self.subTest(case=row['id']):
                code = row['expected']['code']
                if row['id'] == 'builtin-Bytes-unused-helper':
                    adoption = json.loads((PACKET / 'bytes/adoption.json').read_text())
                    self.assertEqual(len(adoption['cases']), 1)
                    selected = adoption['cases'][0]
                    self.assertEqual(selected['id'], row['id'])
                    self.assertEqual(selected['historical'], row['expected'])
                    self.assertEqual(selected['normal'], {'status': 'checked'})
                    checked = source_group(row['files'], library, profile)
                    self.assertFalse(checked.count_resource_profile)
                    self.assertEqual(checked.api('run')['profile'], 'scalar-0')
                    continue
                elif row['id'] == 'builtin-Words-unused-helper':
                    adoption = json.loads((PACKET / 'words/ADOPTION.json').read_text())
                    selected = next(c for c in adoption['adoptions'] if c.get('id') == row['id'])
                    self.assertEqual(selected['historical'], row['expected'])
                    self.assertEqual(selected['normal'], {'status': 'checked'})
                    source_group(row['files'], library, profile)
                    continue
                elif row['id'] == 'resource-composition':
                    # The original packet remains immutable. R1 intentionally
                    # admits this shape with a real provider (see its separate
                    # preregistered M1 contract); omitting that provider is still
                    # an invalid library binding, not an ownership witness.
                    self.assertEqual(code, 'S_RESOURCE')
                    code = 'S_LIBRARY'
                elif row['id'] == 'failure-scope-composition':
                    adoption = json.loads((ROOT / 'surface/tests/resources/count-iteration/scopes/adoption.json').read_text())
                    selected = next(c for c in adoption['cases'] if c['id'] == row['id'])
                    self.assertEqual(selected['historical'], row['expected'])
                    code = selected['R2_without_provider']['code']
                self.refused(code, lambda: source_group(row['files'], library, profile))

    def test_profile_preflight_precedes_projection_provider_expansion(self):
        text = ('module preflight; domain N=0..4; sum Read {Err,Ok(N)} '
                'core {missing_provider}->Read; '
                'pub run(n:N)->N {for i in 0..n {} return 0;}')
        self.refused('S_UNSUPPORTED', lambda: Checked(text, source_profile=SourceProfile.CONTROL))
        self.refused('S_UNSUPPORTED', lambda: source_group({'source.vive': text}, profile=SourceProfile.CONTROL))


if __name__ == '__main__': unittest.main()
