"""Raw-owner factory Source checks; synthetic provider, no Core/native execution."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tests.component.test_collection_instances import provider

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/factories'


class OwnedFactories(unittest.TestCase):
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
            factory = next(fn for name, fn in model.functions.items() if name.split('.')[-1] == 'wrap')
            product = model.owned_records[factory.result]
            self.assertEqual(factory.parameter_types[0].root().name, product.owner_nominal)
            self.assertEqual(factory.modes['child'], 'take')
            self.assertNotIn(factory.result, model.resources)
            self.assertEqual(model.api('run')['functions']['run']['result'], {'Result': ['Wide', 'Code']})
            self.assertTrue(model._ownership_validated)

    def test_four_frozen_static_recipes(self):
        for row in self.packet['static_controls']:
            self.assertEqual(self.source.count(row['old']), 1)
            source = self.source.replace(row['old'], row['new']) + row.get('append', '')
            with self.subTest(actor=row['id']):
                self.refused(source, row['expected_code_forecast'])

    def test_edit_view_wrapped_results_and_multiple_owners_stay_closed(self):
        for mode in ('edit', 'view'):
            self.refused(self.source.replace('wrap(take child:', f'wrap({mode} child:'), 'S_RESOURCE')
        self.refused(self.source.replace('flow:Flow)->Bundle {', 'flow:Flow)->Result[Bundle,Code] {'),
                     'S_UNSUPPORTED')
        self.refused(self.source.replace('wrap(take child:Numbers,', 'wrap(take child:Numbers,take second:Numbers,'),
                     'S_RESOURCE')
        self.refused(self.source.replace('wrap(take child:Numbers,', 'wrap('), 'S_UNSUPPORTED')

    def test_inference_keeps_scalar_extras_and_rejects_extra_record(self):
        source = self.source.replace('wrap(take child:Numbers,stamp:Wide,ready:Bool,flow:Flow)',
                                     'wrap(take child:Numbers,stamp,ready,flow)')
        for direct in (False, True):
            model = self.checked(source, direct=direct)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))
            fn = next(fn for name, fn in model.functions.items() if name.split('.')[-1] == 'wrap')
            self.assertEqual([str(t.root().name).split('.')[-1] for t in fn.parameter_types],
                             ['Numbers', 'Wide', 'Bool', 'Flow'])
        source = self.source.replace('wrap(take child:Numbers,', 'wrap(take child:Numbers,extra,')
        source = source.replace('wrap(owner,guarded_stamp', 'wrap(owner,Pair(n),guarded_stamp')
        self.refused(source + '\nrecord Pair { value:Wide; }\n', 'S_UNSUPPORTED')

    def test_consumed_child_cannot_escape_or_be_abandoned(self):
        self.refused(self.source.replace('return bundle;', 'return child;'), 'S_TYPE')
        self.refused(self.source.replace('return consume(next);', 'return Err(0);'), 'S_RESOURCE')
        self.refused(self.source.replace('return bundle;', 'return Bundle(child,Meta(stamp),ready);'), 'S_RESOURCE')

    def test_both_emitters_keep_existing_typed_transfer_path(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            product, = model.owned_records.values()
            for emit in (lambda: Emitter(model).program_export('run'), lambda: emit_shared(model, 'run')):
                core, mapping = emit()
                self.assertIn('private resource ' + product.core_name + ' ', core)
                self.assertIn('call ' + product.core_name + '_make ', core)
                self.assertIn('move ', core)
                self.assertNotIn('drop box', core)
                self.assertTrue(mapping)


if __name__ == '__main__':
    unittest.main()
