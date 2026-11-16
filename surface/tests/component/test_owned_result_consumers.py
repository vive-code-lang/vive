"""Synthetic-provider admission only; ten literal consumer histories run separately."""
from pathlib import Path
import re
import unittest

from surface.tests.native import Diagnostic, export
from surface.tests.owned_wrapper_cases import WrapperCase, at, carrier, expression_types, product

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/result-consumers'


class OwnedResultConsumers(WrapperCase, unittest.TestCase):
    packet_dir = PACKET

    def test_ten_literal_contexts_admit_exact_taken_carrier_without_public_layout(self):
        self.assertEqual(len(self.packet['cases']), 10)
        for direct in (False, True):
            model = self.checked(direct=direct)
            fn = model.functions['settle']
            kind = {'Result': ['Bundle', 'Code']}
            self.assertEqual(fn['parameters'][0], ['pending', kind])
            self.assertEqual(fn['access']['pending'], 'take')
            self.assertEqual(kind, model.functions['make']['result'])
            types = expression_types(model, 'run')
            self.assertEqual(types[at(self.source, 'settle(pending,flow,call_gate', 'pending')], kind)
            self.assertEqual(types[at(self.source, 'settle(pending,flow,call_gate', 'call_gate')], 'Wide')
            types = expression_types(model, 'settle')
            self.assertEqual(types[at(self.source, 'match pending', 'pending')], kind)
            self.assert_entry(model)
            api = model.api('run')
            self.assertFalse(any(api.get(k) for k in ('records', 'record_words', 'resources', 'sums')))
            with self.assertRaises(Diagnostic) as caught:
                export(model, 'settle')
            self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_six_frozen_static_recipes(self):
        for row in self.packet['static_controls']:
            self.assertEqual(self.source.count(row['old']), 1)
            with self.subTest(actor=row['id']):
                self.refused(self.source.replace(row['old'], row['new']) + row.get('append', ''), row['expected_code_forecast'])

    def test_consumer_parameter_selects_carrier_even_without_a_factory(self):
        source = self.source[:self.source.index('make(')] + self.source[self.source.index('consume('):]
        source = source[:source.index('pub run(')] + 'pub run(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Result[Wide,Code] { return Ok(0); }\n'
        for direct in (False, True):
            model = self.checked(source, direct)
            self.assertNotIn('make', model.functions)
            fn = model.functions['settle']
            self.assertEqual(fn['parameters'][0], ['pending', {'Result': ['Bundle', 'Code']}])
            self.assertEqual(fn['access']['pending'], 'take')

    def test_modes_multiple_carriers_and_non_scalar_extras_remain_closed(self):
        for mode in ('edit', 'view'):
            self.refused(self.source.replace('settle(take pending:', f'settle({mode} pending:'), 'S_RESOURCE')
        self.refused(self.source.replace('settle(take pending:Result[Bundle,Code],', 'settle(take pending:Result[Bundle,Code],take other:Result[Bundle,Code],'), 'S_RESOURCE')
        self.refused(self.source.replace('flow:Flow,gate:Wide)->Result[Wide,Code]', 'flow:Result[Wide,Code],gate:Wide)->Result[Wide,Code]'), 'S_UNSUPPORTED')
        self.refused(self.source.replace('flow:Flow,gate:Wide)->Result[Wide,Code]', 'flow:Flow,take gate:Numbers)->Result[Wide,Code]'), 'S_UNSUPPORTED')
        self.refused(self.source.replace('flow:Flow,gate:Wide)->Result[Wide,Code]', 'flow:Flow,gate:Wide)->Bundle'), 'S_UNSUPPORTED')
        self.refused(self.source.replace('settle(take pending:Result[Bundle,Code]', 'settle(take pending:Result[Bundle,Bundle]'), 'S_TYPE')

    def test_scalar_extra_inference_preserves_shape_but_rejects_inferred_record(self):
        source = self.source.replace('settle(take pending:Result[Bundle,Code],flow:Flow,gate:Wide)', 'settle(take pending:Result[Bundle,Code],flow,gate)')
        for direct in (False, True):
            model = self.checked(source, direct)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))
            self.assertEqual([ty for _, ty in model.functions['settle']['parameters'][1:]], ['Flow', 'Wide'])
        source = self.source.replace('flow:Flow,gate:Wide)->Result[Wide,Code]', 'flow:Flow,gate:Wide,extra)->Result[Wide,Code]').replace('settle(pending,flow,call_gate(n,flow))', 'settle(pending,flow,call_gate(n,flow),Pair(n))')
        self.refused(source + '\nrecord Pair { value:Wide; }\n', 'S_UNSUPPORTED')

    def test_factory_scalar_input_policy_and_stored_controls_remain_admitted(self):
        for directory in ('result-candidate', 'result-stored'):
            source = (PACKET.parent / directory / 'source.vive').read_text()
            self.checked(source)
        self.refused(self.source.replace('make(n:Wide,', 'make(n:Result[Bundle,Code],'), 'S_RESOURCE')
        self.refused(self.source.replace('make(n:Wide,', 'make(n,'), 'S_SIGNATURE')

    def test_both_emitters_use_one_typed_carrier_parameter(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            for calls in ('inline', 'shared'):
                core, mapping = export(model, 'run', calls=calls)
                name = carrier(core, product(model)['coreName'])
                self.assertTrue(mapping)
                if calls == 'shared':
                    headers = [line for line in core.splitlines() if re.match(r'(?:private )?proc ', line)]
                    taken = []
                    for header in headers:
                        for formal in re.findall(r'(\w+):'+re.escape(name)+r'\b', header):
                            _, exits = header.split(' ok ', 1)
                            ok, err = exits.split(' err ', 1)
                            if formal not in ok.split() and formal not in err.split():
                                taken.append(formal)
                    self.assertEqual(len(taken), 1)
