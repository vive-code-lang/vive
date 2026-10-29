"""Declared caller-held inputs stay typed, anchored and accounted on every path."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.operation_trees import derive, emit_private

ROOT = Path(__file__).resolve().parents[2]


class LexicalInputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = json.loads((ROOT / 'surface/tests/operations/whole_read/lexical/cases.json').read_text())
        report = json.loads((ROOT / 'docs/research/results/staged-whole-read-surface-units.json').read_text())
        cls.interface = json.loads(next(c['stdout'] for c in report['commands'] if c['label'] == 'baseline-public-provider'))
        # Independent declaration fixture for the Core-authored handlers.
        # Actual source queries and execution belong to the integration receiver.
        fields = {f['name']: f for p in cls.interface['procedures'] for f in p['formals']}
        field_types = dict(both=('target_first', 'both'), ack=('late_ack', 'notice'),
                           data=('target_first', 'data'), late=('target_first', 'late'), next=('recycle', 'next'))
        for name, inputs in [('on_pending', ['both', 'ack']), ('on_late', ['data', 'late']),
                             ('on_ready', ['data', 'next']), ('on_retired', ['data'])]:
            proc = deepcopy(next(p for p in cls.interface['procedures'] if p['name'] == 'close_ready'))
            proc['name'] = name
            proc['formals'] = [deepcopy(fields['slot'])]
            for role in inputs:
                source, formal = field_types[role]
                field = deepcopy(next(f for p in cls.interface['procedures'] if p['name'] == source
                                      for f in p['formals'] if f['name'] == formal))
                field.update(name=role, entry=True, ok=False, err=False)
                proc['formals'].append(field)
            for word in ('kind', 'payload', 'identity', 'receipt'):
                proc['formals'].append(dict(name=word, ty={'kind': 'word'}, loanFrom=None,
                                           entry=False, ok=True, err=False))
            cls.interface['procedures'].append(proc)

    def plan(self, value=None, interface=None):
        value = deepcopy(self.corpus['plan'] if value is None else value)
        library = CoreLibrary(ROOT / self.corpus['provider'], self.interface if interface is None else interface)
        return derive(library, **value)

    def test_explicit_extra_role_and_handler_outer_exits(self):
        plan = self.plan()
        for edge in ('entry', 'ok', 'err'):
            self.assertEqual(list(plan.boundary.roles(edge)), self.corpus['expected'][edge])
        extra = next(f for f in plan.boundary.formals if f.name == 'ack')
        self.assertEqual(vars(extra), self.corpus['expected']['extra'])
        code = emit_private(plan, 'finish_read')
        self.assertIn('call on_pending', code)
        self.assertNotIn('fixture_ready', code)
        self.assertEqual(code.count('  return ok'), 4)
        self.assertEqual(code.count('  return err'), 4)

    def test_all_frozen_input_and_frame_misuses_reject(self):
        for case in self.corpus['negative']:
            plan = deepcopy(self.corpus['plan']); interface = deepcopy(self.interface)
            extra = plan['extra_inputs'][0]; first = plan['arms']['ok'][0]
            late_handler = first['err'][0]
            kind = case['id']
            if kind == 'missing-extra-input': plan['extra_inputs'] = []
            elif kind == 'misspelled-selector': extra['formal'] = 'notcie'
            elif kind == 'output-selected-as-input': extra['formal'] = 'done'
            elif kind == 'shadow-initial-role': extra['name'] = 'value'
            elif kind == 'duplicate-extra-input': plan['extra_inputs'].append(deepcopy(extra))
            elif kind == 'wrong-root': extra['anchor'] = 'other'
            elif kind == 'fresh-foreign-root': extra['formal'] = 'slot'
            elif kind == 'leftover-ack':
                plan['arms']['err'] = [{'return': 'err', 'roles': ['both']}]
            elif kind == 'recycle-late-duty':
                first['ok'][0]['actuals']['done'] = 'late'
            elif kind == 'handler-refusal-keeps-success':
                late_handler['err'] = deepcopy(late_handler['ok'])
            elif kind == 'handler-new-duty':
                proc = next(p for p in interface['procedures'] if p['name'] == 'on_late')
                field = deepcopy(proc['formals'][2]); field.update(name='debt', entry=False, ok=True, err=True)
                proc['formals'].append(field)
                late_handler['actuals']['debt'] = 'debt'
            elif kind == 'frame-budget':
                plan['extra_inputs'] = [{**extra, 'name': 'ack' + str(i)} for i in range(256)]
            else: self.fail('unimplemented frozen misuse ' + kind)
            with self.subTest(case=kind), self.assertRaises(ValueError):
                self.plan(plan, interface)

    def test_provider_formal_changes_require_fresh_contract_repair(self):
        interface = deepcopy(self.interface)
        notice = next(f for p in interface['procedures'] if p['name'] == 'late_ack'
                      for f in p['formals'] if f['name'] == 'notice')
        notice['ty']['arguments'][0]['name'] = 'Target'
        with self.assertRaises(ValueError): self.plan(interface=interface)
        for malformed in (None, {}, ['ack'], [dict(name='ack')]):
            source = deepcopy(self.corpus['plan']); source['extra_inputs'] = malformed
            with self.subTest(value=malformed), self.assertRaises(ValueError): self.plan(source)


if __name__ == '__main__':
    unittest.main()
