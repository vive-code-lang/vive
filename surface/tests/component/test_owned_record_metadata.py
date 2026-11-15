"""Synthetic Source controls for nested copyable metadata; native cases separate."""
import json
from pathlib import Path
import unittest

from surface.compiler.frontend import Emitter
from surface.compiler.shared import emit_shared
from surface.tests.component import test_owned_result_consumers as helpers

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/record-metadata'


class OwnedRecordMetadata(unittest.TestCase):
    checked = helpers.OwnedResultConsumers.checked
    refused = helpers.OwnedResultConsumers.refused

    def setUp(self):
        helpers.OwnedResultConsumers.setUp(self)
        self.source = (PACKET / 'source.vive').read_text()
        self.packet = json.loads((PACKET / 'CASES.json').read_text())
        self.adoptions = json.loads((PACKET / 'ADOPTIONS.json').read_text())['controls']

    def test_logical_fields_preserve_flattened_offsets_and_record_snapshots(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            self.assertTrue(model._ownership_validated)
            product = model.owned_records['Bundle']
            self.assertEqual(product.metadata_words,4)
            self.assertEqual([(f.kind,f.width,f.leaf_types) for f in product.metadata],
                             [('Extra',3,('Meta','Bool','Meta')),('Meta',1,('Meta',))])
            self.assertEqual(len(product.core_fields),5)
            for emit in (lambda: Emitter(model).program_export('run'),lambda: emit_shared(model,'run')):
                core, mapping = emit()
                self.assertIn('private resource '+product.core_name,core)
                self.assertTrue(mapping)
            self.assertEqual(model.api('run')['functions']['run'],
                             dict(parameters=self.packet['parameters'],result=self.packet['result']))

    def test_six_frozen_metadata_misuse_forecasts(self):
        for row in self.packet['static_controls']:
            with self.subTest(actor=row['id']):
                self.assertEqual(self.source.count(row['old']),1)
                self.refused(self.source.replace(row['old'],row['new'])+row.get('append',''),
                             self.adoptions.get(row['id'],{}).get('actual',row['expected_code_forecast']))

    def test_discarded_metadata_still_emits_guards_for_all_leaf_words(self):
        source = self.source.replace('(child,extra,tail) := box;','(child,_,_) := box;').replace(
            'score := Wide(value)+Wide(extra.info.stamp)+3*Wide(extra.mark)+Wide(tail);\n                    if extra.info.ready { return Ok(score+1); }',
            'score := Wide(value);')
        for direct in (False,True):
            model = self.checked(source,direct)
            self.assertEqual(model.owned_records['Bundle'].metadata_words,4)
            for emit in (lambda: Emitter(model).program_export('run'),lambda: emit_shared(model,'run')):
                core, mapping = emit()
                self.assertTrue(mapping)
                self.assertIn('OwnedSurface0_unpack',core)
