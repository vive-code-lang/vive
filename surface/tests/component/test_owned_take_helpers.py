"""Private take-wrapper Source controls; synthetic provider, no target execution."""
from pathlib import Path
import re
import unittest

from surface.tests.native import export
from surface.tests.owned_wrapper_cases import WrapperCase, emitted, product

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/take-helpers'


class OwnedTakeHelpers(WrapperCase, unittest.TestCase):
    packet_dir = PACKET

    def test_frozen_source_admits_without_executing_six_histories(self):
        self.assertEqual(len(self.packet['cases']), 6)
        for direct in (False, True):
            model = self.checked(direct=direct)
            helper = model.functions['consume']
            name, wrapper = helper['parameters'][0]
            self.assertEqual([name, wrapper], ['bundle', 'Bundle'])
            self.assertEqual(product(model, wrapper)['ownerNominal'], 'Numbers')
            self.assertNotIn(wrapper, model.observation['resources'])
            self.assertEqual(helper['access'][name], 'take')
            self.assert_entry(model)

    def test_four_frozen_static_recipes(self):
        for row in self.packet['static_controls']:
            source = self.source
            if 'old' in row:
                self.assertEqual(source.count(row['old']), 1)
                source = source.replace(row['old'], row['new'])
            with self.subTest(actor=row['id']):
                self.refused(source + row.get('append', ''), row['expected_code_forecast'])

    def test_edit_view_and_wrapper_results_remain_closed(self):
        for mode in ('edit', 'view'):
            self.refused(self.source.replace('consume(take bundle:', f'consume({mode} bundle:'), 'S_RESOURCE')
        for result, code in [('Bundle', 'S_RESOURCE'), ('Result[Bundle,Code]', 'S_UNSUPPORTED')]:
            source = self.source.replace('consume(take bundle:Bundle,flow:Flow,gate:Wide)->Result[Wide,Code]',
                                         f'consume(take bundle:Bundle,flow:Flow,gate:Wide)->{result}')
            # Direct returns are now selected, but this old body returns Err/Ok
            # expressions rather than an available named wrapper.
            self.refused(source, code)
        self.refused(self.source.replace('flow:Flow,gate:Wide)', 'flow:Result[Wide,Code],gate:Wide)'),
                     'S_UNSUPPORTED')
        self.refused(self.source.replace('flow:Flow,gate:Wide)', 'flow:Numbers,gate:Wide)'),
                     'S_UNSUPPORTED')

    def test_actual_requires_exact_named_wrapper(self):
        self.refused(self.source.replace('return consume(bundle,flow,gate);',
                                        'return consume(Bundle(owner,Meta(n),flag),flow,gate);'), 'S_RESOURCE')
        source = self.source.replace('bundle := Bundle(', 'bundle := OtherBundle(')
        source += '\nrecord OtherBundle { data:Numbers; stamp:Meta; ready:Bool; }\n'
        self.refused(source, 'S_TYPE')

    def test_inference_does_not_promote_extra_record_or_wrapper(self):
        source = self.source.replace('consume(take bundle:Bundle,flow:Flow,gate:Wide)',
                                     'consume(take bundle:Bundle,flow:Flow,gate:Wide,extra)')
        source = source.replace('return consume(bundle,flow,gate);',
                                'return consume(bundle,flow,gate,Pair(n));')
        self.refused(source + '\nrecord Pair { value:Wide; }\n', 'S_UNSUPPORTED')
        self.refused(self.source.replace('consume(take bundle:Bundle,', 'consume(bundle,'), 'S_INFERENCE')

    def test_unsettled_take_entry_refuses(self):
        start = self.source.index(' {', self.source.index('consume(take'))
        end = self.source.index('\npub run', start)
        self.refused(self.source[:start] + ' { return Err(0); }\n' + self.source[end:], 'S_RESOURCE')

    def test_shared_failure_root_is_not_an_already_emitted_cleanup_label(self):
        core, _ = export(self.checked(), 'run', calls='shared')
        procedures = re.split(r'(?m)^(?:private )?proc ', core)[1:]
        self.assertGreater(len(procedures), 1)
        for procedure in procedures:
            labels = re.findall(r'(?m)^([A-Za-z_][A-Za-z_0-9]*):$', procedure)
            self.assertEqual(len(labels), len(set(labels)), procedure.splitlines()[0])

    def test_scalar_inference_preserves_api_and_emitters(self):
        inferred = self.source.replace('consume(take bundle:Bundle,flow:Flow,gate:Wide)',
                                       'consume(take bundle:Bundle,flow,gate)')
        for direct in (False, True):
            typed, model = self.checked(direct=direct), self.checked(inferred, direct=direct)
            self.assertEqual(model.api('run'), typed.api('run'))
            helper = model.functions['consume']
            self.assertEqual([ty for _, ty in helper['parameters']],
                             ['Bundle', 'Flow', 'Wide'])
            for core, mapping in emitted(model):
                self.assertIn('private resource ', core)
                self.assertTrue(mapping)


if __name__ == '__main__':
    unittest.main()
