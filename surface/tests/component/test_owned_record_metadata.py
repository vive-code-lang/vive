"""Synthetic Source controls for nested copyable metadata; native cases separate."""
from pathlib import Path
import json
import unittest

from surface.tests.owned_wrapper_cases import WrapperCase, at, emitted, product

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/record-metadata'


class OwnedRecordMetadata(WrapperCase, unittest.TestCase):
    packet_dir = PACKET

    def setUp(self):
        super().setUp()
        self.adoptions = json.loads((PACKET / 'ADOPTIONS.json').read_text())['controls']

    def test_logical_fields_preserve_flattened_offsets_and_record_snapshots(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            shape = product(model)
            self.assertEqual(shape['metadataWords'], 4)
            self.assertEqual([(f['kind'], f['width'], f['leafTypes']) for f in shape['metadata']],
                             [('Extra', 3, ['Meta', 'Bool', 'Meta']), ('Meta', 1, ['Meta'])])
            self.assertEqual(len(shape['coreFields']), 5)
            for core, mapping in emitted(model):
                self.assertIn('private resource ' + shape['coreName'], core)
                self.assertTrue(mapping)
            self.assertEqual(model.api('run')['functions']['run'],
                             dict(parameters=self.packet['parameters'],result=self.packet['result']))

    def test_six_frozen_metadata_misuse_forecasts(self):
        for row in self.packet['static_controls']:
            with self.subTest(actor=row['id']):
                self.assertEqual(self.source.count(row['old']),1)
                local_errors = {'more-than-four-flattened-metadata-leaves': 'S_ARITY',
                                'owner-smuggled-through-copyable-metadata': 'S_ARITY',
                                'outcome-metadata-not-selected': 'S_RESULT'}
                expected = self.adoptions.get(row['id'], {}).get('actual', row['expected_code_forecast'])
                self.refused(self.source.replace(row['old'],row['new'])+row.get('append',''),
                             local_errors.get(row['id'], expected))

    def test_discarded_metadata_still_emits_guards_for_all_leaf_words(self):
        source = self.source.replace('(child,extra,tail) := box;','(child,_,_) := box;').replace(
            'score := Wide(value)+Wide(extra.info.stamp)+3*Wide(extra.mark)+Wide(tail);\n                    if extra.info.ready { return Ok(score+1); }',
            'score := Wide(value);')
        for direct in (False,True):
            model = self.checked(source,direct)
            self.assertEqual(product(model)['metadataWords'],4)
            for core, mapping in emitted(model):
                self.assertTrue(mapping)
                line, _ = at(source, '(child,_,_) := box;', '(')
                mapped = [core.splitlines()[r['core_line'] - 1].split() for r in mapping if r['line'] == line]
                unpack, = [row for row in mapped if row[0] == 'unpack']
                self.assertEqual(len(unpack), 7)
                guards = [(row[1], row[2]) for row in mapped if row[0] == 'le']
                self.assertEqual(guards, list(zip(unpack[3:], ['17', '1', '17', '17'])))
