"""Direct wrapper-return Source checks with synthetic provider; runtime is separate."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.ownership import check_ownership
from surface.compiler.shared import emit_shared
from surface.tests.component.test_collection_instances import provider

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/returns'


class OwnedReturns(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET / 'source.vive').read_text()
        self.packet = json.loads((PACKET / 'CASES.json').read_text())
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / 'source.vive'
        for name in ('Popen', 'run', 'check_output'):
            guard = patch.object(subprocess, name, side_effect=AssertionError('Source-only control'))
            guard.start()
            self.addCleanup(guard.stop)

    def checked(self, source=None, *, direct=False):
        source = self.source if source is None else source
        if direct:
            return Checked(source, provider())
        self.path.write_text(source)
        return load(self.path, provider())

    def refused(self, source, code):
        for direct in (False, True):
            with self.subTest(direct=direct), self.assertRaises(Diagnostic) as caught:
                self.checked(source, direct=direct)
            self.assertEqual(caught.exception.code, code)

    def test_frozen_source_admits_without_executing_six_histories(self):
        self.assertEqual(len(self.packet['cases']), 6)
        for direct in (False, True):
            model = self.checked(direct=direct)
            self.assertTrue(model._ownership_validated)
            self.assertEqual(model.api('run')['functions']['run']['result'], {'Result': ['Wide', 'Code']})
            for name, fn in model.functions.items():
                if name.split('.')[-1] in ('forward', 'rebuild'):
                    self.assertIsInstance(fn.result, str)
                    self.assertIn(fn.result, model.owned_records)
                    self.assertEqual(fn.result, fn.parameter_types[0].root().name)
                    self.assertNotIn(fn.result, model.resources)
            nodes = [node for fn in model.functions.values() for node in self.walk(fn.body)]
            self.assertEqual(sum(node.kind == 'owned_return' for node in nodes), 3)

    def walk(self, body):
        if isinstance(body, list):
            for node in body:
                yield from self.walk(node)
        elif hasattr(body, 'kind'):
            yield body
            for child in body.children:
                yield from self.walk(child)
            if body.kind in ('match', 'owner_match'):
                for arm in body.value:
                    yield from self.walk(arm.children)

    def test_four_frozen_static_recipes(self):
        for row in self.packet['static_controls']:
            source = self.source
            if 'old' in row:
                self.assertEqual(source.count(row['old']), 1)
                source = source.replace(row['old'], row['new'])
            with self.subTest(actor=row['id']):
                self.refused(source + row.get('append', ''), row['expected_code_forecast'])

    def test_named_input_can_be_returned_but_consumed_old_name_cannot(self):
        source = self.source.replace('next := rebuild(bundle,flow);\n    return next;', 'return bundle;')
        self.assertTrue(self.checked(source)._ownership_validated)
        self.refused(self.source.replace('return next;', 'return bundle;'), 'S_RESOURCE')

    def test_result_requires_named_return_and_fresh_call_binding(self):
        self.refused(self.source.replace('return next;', 'return rebuild(bundle,flow);'), 'S_RESOURCE')
        self.refused(self.source.replace('return rebuilt;', 'return Bundle(child,stamp,ready);'), 'S_RESOURCE')
        self.refused(self.source.replace('next := forward(bundle,flow,gate);',
                                        'bundle = forward(bundle,flow,gate);'), 'S_RESOURCE')
        self.refused(self.source.replace('return consume(next);', 'return Err(0);'), 'S_RESOURCE')

    def test_wrapped_public_factory_and_other_nominal_results_stay_closed(self):
        self.refused(self.source.replace('forward(take bundle:Bundle,flow:Flow,gate:Wide)->Bundle',
                                        'forward(take bundle:Bundle,flow:Flow,gate:Wide)->Result[Bundle,Code]'),
                     'S_UNSUPPORTED')
        self.refused(self.source.replace('forward(take bundle:Bundle,flow:Flow,gate:Wide)->Bundle',
                                        'forward(flow:Flow,gate:Wide)->Bundle'), 'S_UNSUPPORTED')
        source = self.source.replace('forward(take bundle:Bundle,flow:Flow,gate:Wide)->Bundle',
                                     'forward(take bundle:Bundle,flow:Flow,gate:Wide)->OtherBundle')
        self.refused(source + '\nrecord OtherBundle { data:Numbers; stamp:Meta; ready:Bool; }\n', 'S_TYPE')

    def test_both_emitters_keep_typed_wrapper_return_workers(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            product, = model.owned_records.values()
            for emit in (lambda: Emitter(model).program_export('run'), lambda: emit_shared(model, 'run')):
                core, mapping = emit()
                self.assertIn('private resource ' + product.core_name + ' ', core)
                self.assertIn('move ', core)
                self.assertNotIn('drop box', core)
                self.assertTrue(mapping)

    def test_existing_restrictive_single_owner_profile_sees_wrapper_producer(self):
        model = self.checked(direct=True)
        with self.assertRaises(Diagnostic) as caught:
            check_ownership(model, single_owner_functions=('forward',))
        self.assertEqual(caught.exception.code, 'S_SCOPE')

    def test_inferred_scalar_extras_preserve_public_api(self):
        source = self.source.replace('forward(take bundle:Bundle,flow:Flow,gate:Wide)',
                                     'forward(take bundle:Bundle,flow,gate)')
        source = source.replace('rebuild(take bundle:Bundle,flow:Flow)', 'rebuild(take bundle:Bundle,flow)')
        for direct in (False, True):
            model = self.checked(source, direct=direct)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))
            fn = next(fn for name, fn in model.functions.items() if name.split('.')[-1] == 'forward')
            self.assertEqual([str(t.root().name).split('.')[-1] for t in fn.parameter_types],
                             ['Bundle', 'Flow', 'Wide'])


if __name__ == '__main__':
    unittest.main()
