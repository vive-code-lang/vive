"""Frozen lexical sources retain exact boundaries and expose provider-dependent binding."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.native import Provider, Diagnostic, parse
from surface.tests.fixtures.operations import Unit



ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/operations/whole_read/lexical/source'


class LexicalSource(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((HERE / 'cases.json').read_text())
        cls.boundary = json.loads((HERE / 'boundary.json').read_text())['formals']
        cls.source = (HERE / 'selector.vive').read_text()
        record = json.loads((ROOT / 'docs/research/results/operation-lexical-plan.json').read_text())
        cls.interface = json.loads(next(c['stdout'] for c in record['commands'] if c['label'] == 'baseline-query'))

    def compile(self, source=None, interface=None):
        library = Provider(ROOT / 'core/bench/resource/owned-read/protocol.vive',
                              self.interface if interface is None else interface)
        return Unit(self.source if source is None else source, library, source_name='candidate.vive')

    def test_both_frozen_sources_match_independent_boundary_and_each_other(self):
        units = []
        for name in self.cases['positive']:
            text = (HERE / name).read_text(); unit = self.compile(text); units.append(unit)
            self.assertEqual(unit.contract()['roles'], self.boundary)
            self.assertEqual(unit.contract()['result_fields'], self.cases['expected']['result_fields'])
            for edge in ('entry', 'ok', 'err'):
                self.assertEqual(list(unit.roles(edge)), self.cases['expected'][edge])
            code, mappings = unit.emit()
            self.assertEqual([m['core_line'] for m in mappings], [i for i, line in enumerate(code.splitlines(), 1)
                              if line.strip() and not line.startswith('import ')])
            for item in mappings:
                self.assertEqual(item['source'], 'candidate.vive')
                self.assertIn(item['column'], range(1, len(text.splitlines()[item['line'] - 1]) + 1))
        self.assertEqual(units[0].contract(), units[1].contract())
        self.assertEqual(units[0].emit()[0], units[1].emit()[0])

    def test_seventeen_frozen_refusals_and_selector_location(self):
        self.assertEqual(len(self.cases['negative']), 17)
        for case in self.cases['negative']:
            self.assertEqual(self.source.count(case['old']), 1)
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic) as caught:
                self.compile(self.source.replace(case['old'], case['new']))
            self.assertEqual(caught.exception.code, case['code'])
        text = self.source.replace('notice(slot))', 'notice(slot),spare:late_ack.absent(slot))', 1)
        with self.assertRaises(Diagnostic) as caught: self.compile(text)
        site = caught.exception.token
        self.assertTrue(text.splitlines()[site.line-1][site.column-1:].startswith('spare'))
        self.assertEqual(caught.exception.token.line, 2)

    def test_syntax_precedes_provider_and_existing_public_rules_are_not_reused(self):
        # Parse needs no provider and never guesses from checked declarations.
        parsed = parse(self.source)
        self.assertEqual(parsed['declarations'][0]['name']['text'], 'finish')
        self.assertEqual(self.compile().contract()['extra_inputs'][0]['name'], 'ack')
        malformed = self.source.replace('return on_ready();', 'return on_ready(); return err();')
        with self.assertRaises(Diagnostic) as caught: Unit(malformed, None)
        self.assertEqual(caught.exception.code, 'S_LEX_SCOPE')
        with self.assertRaises(Diagnostic) as caught:
            self.compile(self.source.replace('return on_ready();', 'return(kind,payload,identity,receipt);'))
        self.assertEqual(caught.exception.code, 'S_SYNTAX')

    def test_context_records_every_actual_call_and_untouched_caller_slot(self):
        dependencies = self.compile().contract()['resolved_calls']
        self.assertEqual([d['operation'] for d in dependencies],
            ['target_first', 'late_ack', 'recycle', 'on_ready', 'on_retired', 'on_late', 'on_pending'])
        self.assertEqual(dependencies[0]['ambient_before'], ['ack'])
        self.assertEqual(dependencies[0]['bound_literals'], {'value': 0})
        self.assertEqual(dependencies[1]['ambient_before'], ['data'])
        self.assertEqual(dependencies[2]['ambient_before'], ['data'])
        ack = next(b for b in dependencies[1]['bindings'] if b['formal'] == 'notice')
        self.assertEqual(ack['actual'], 'ack'); self.assertEqual(ack['anchor'], 'slot')

    def test_provider_reorder_rename_and_explicit_repair(self):
        baseline = self.compile().contract()
        reordered = deepcopy(self.interface)
        for proc in reordered['procedures']:
            if proc['name'] in ('late_ack', 'on_ready'): proc['formals'].reverse()
        changed = self.compile(interface=reordered).contract()
        self.assertEqual(changed['roles'], baseline['roles'])
        for old, new in zip(baseline['resolved_calls'], changed['resolved_calls']):
            self.assertEqual(sorted(old['bindings'], key=lambda b: b['formal']),
                             sorted(new['bindings'], key=lambda b: b['formal']))
        renamed = deepcopy(self.interface)
        field = next(f for p in renamed['procedures'] if p['name'] == 'on_ready'
                     for f in p['formals'] if f['name'] == 'identity')
        field['name'] = 'generation'
        with self.assertRaises(Diagnostic): self.compile(interface=renamed)
        repaired = self.compile(self.source.replace('return on_ready();',
            'return on_ready(generation:identity);'), renamed).contract()
        self.assertEqual(repaired['roles'], baseline['roles'])
        self.assertNotEqual(repaired['resolved_calls'], baseline['resolved_calls'])

    def test_new_ambient_borrow_is_visible_even_with_unchanged_outer_frames(self):
        interface = deepcopy(self.interface)
        callee = next(p for p in interface['procedures'] if p['name'] == 'late_ack')
        callee['formals'].append(dict(name='context', ty={'kind': 'buffer', 'element': {'kind': 'word'}},
                                      loanFrom=None, entry=True, ok=True, err=True))
        before, after = (self.compile(interface=i).contract() for i in (self.interface, interface))
        self.assertEqual(before['roles'], after['roles'])
        self.assertNotEqual(before['resolved_calls'], after['resolved_calls'])
        call = next(d for d in after['resolved_calls'] if d['operation'] == 'late_ack')
        self.assertEqual(next(b['actual'] for b in call['bindings'] if b['formal'] == 'context'), 'data')
        self.assertEqual(call['ambient_before'], [])

    def test_different_retained_refusal_rejects_and_common_ambient_duty_returns(self):
        interface = deepcopy(self.interface)
        data = next(f for p in interface['procedures'] if p['name'] == 'on_late'
                    for f in p['formals'] if f['name'] == 'data')
        data['err'] = True
        with self.assertRaises(Diagnostic) as caught: self.compile(interface=interface)
        self.assertEqual(caught.exception.code, 'S_LEX_RETURN')
        # This is a metadata/control-flow qualification only. The extra Ready
        # is a caller obligation, not authority to construct one at runtime.
        source = self.source.replace('notice(slot))', 'notice(slot),lease:close_ready.ready(slot))', 1)
        source = source.replace('return on_ready();', 'return on_ready(next:next);')
        unit = self.compile(source)
        for edge in ('entry', 'ok', 'err'): self.assertIn('lease', unit.roles(edge))

    def test_same_typed_output_permutation_changes_bindings_without_changing_types(self):
        baseline = self.compile().contract()
        swapped = self.compile(self.source.replace('return on_ready();',
            'return on_ready(identity:payload,payload:identity);')).contract()
        self.assertEqual(baseline['roles'], swapped['roles'])
        self.assertNotEqual(baseline['resolved_calls'], swapped['resolved_calls'])
        # Native receiver must detect wrong values; this is not a type refusal.

    def test_authored_depth_expanded_actions_and_extra_frame_limits(self):
        deep = 'return on_late();'
        for _ in range(34): deep = 'inspect() {' + deep + '} else {return on_late();}'
        with self.assertRaises(Diagnostic) as caught:
            self.compile(self.source.replace('return on_late();', deep))
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        inputs = ','.join(f'extra{i}:late_ack.notice(slot)' for i in range(256))
        with self.assertRaises(Diagnostic) as caught:
            self.compile(self.source.replace('ack:late_ack.notice(slot)', inputs, 1))
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        interface = deepcopy(self.interface)
        inspect = deepcopy(next(p for p in interface['procedures'] if p['name'] == 'close_ready'))
        inspect.update(name='inspect', formals=inspect['formals'][:1]); interface['procedures'].append(inspect)
        wide = 'return on_late();'
        for _ in range(6): wide = 'inspect() {' + wide + '} else {' + wide + '}'
        text = self.source.replace('return on_late();', wide)
        parse(text)  # Authored source fits; forwarding expansion still needs a bound.
        with self.assertRaises(Diagnostic) as caught: self.compile(text, interface)
        self.assertEqual(caught.exception.code, 'S_LIMIT')


if __name__ == '__main__':
    unittest.main()
