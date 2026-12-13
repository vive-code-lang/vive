"""Replay independent word-map histories through the typed collection imports."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.fixtures.core import BIN, collection_rows

STDLIB = Path(__file__).resolve().parents[1] / 'stdlib'
ENTRIES = STDLIB / 'hashmap-remove-entry'
MEMBERSHIP = STDLIB / 'hashmap-membership'
STORAGE = STDLIB.parents[2] / 'core/std/owned_map_storage.vive'


class StandardHashmap(unittest.TestCase):
    def test_offers_drains_and_owned_iterators(self):
        for name in ('hashmap', 'hashmap-drain', 'hashmap-into', 'hashmap-pair', 'hashset'):
            packet = STDLIB / name
            source = 'insert.vive' if name == 'hashmap' else 'application.vive'
            cases = json.loads((packet / 'CASES.json').read_text())['cases']
            rows = collection_rows(packet / source, cases, entry='run')
            for case, row in zip(cases, rows, strict=True):
                with self.subTest(packet=name, history=case['id']):
                    self.assertEqual(row, case['reference_expected'])

    def test_edits_preserve_residents_and_release_storage(self):
        for name, attempts in [
            ('remove', (1, 1, 1)),
            ('upsert', (1, 1, 1, 1, 2, 1)),
            ('membership', (1, 1, 1, 1, 1, 2, 1)),
            ('capacity', (2, 1, 3, 3, 1, 1)),
            ('clearing', (1, 2, 1, 1, 1)),
            ('remove-entry', (1,) * 9),
        ]:
            packet = STDLIB / ('hashmap-' + name)
            cases = json.loads((packet / 'CASES.json').read_text())
            if name == 'membership':
                cases += json.loads((packet / 'FIBONACCI-CASES.json').read_text())
            rows = collection_rows(packet / 'application.vive', cases, entry='run')
            for case, count, row in zip(cases, attempts, rows, strict=True):
                with self.subTest(history=case['id']):
                    self.assertEqual(row, dict(status='returned', words=case['words'],
                                               allocation_attempts=count, elements_held=0, fault=None))

    def test_insert_only_requires_disposal_when_it_discards_a_duplicate(self):
        signature = """import std.map as h
pub resource Ticket number:word
pub fn capture(edit map:h.Map<word,Ticket>, take key:word, take ticket:Ticket) ! key ticket
"""
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'ticket.vive'
            check = [BIN / 'vive', 'check', path]
            path.write_text(signature + '  h.try_insert(edit map, move key, move ticket)?\n')
            subprocess.run(check, check=True, capture_output=True)
            path.write_text(signature + '  added := h.insert_if_absent(edit map, move key, move ticket)?\n')
            refused = subprocess.run(check, capture_output=True, text=True)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("'Ticket' has no implicit disposer", refused.stderr)

    def test_current_collision_cases_reach_a_wrapped_probe_chain(self):
        entries = {row['id']: row['inputs'] for row in json.loads((ENTRIES/'CASES.json').read_text())}
        home_remove = entries['fibonacci-wrap-home-remove']
        first, second, third = (home_remove[i] for i in (1, 3, 5))
        displaced = entries['fibonacci-wrap-displaced-remove']
        upserted = entries['fibonacci-wrap-upsert-in-place']
        membership, = json.loads((MEMBERSHIP/'FIBONACCI-CASES.json').read_text())
        self.assertEqual((displaced[1], displaced[3], displaced[5]), (first, second, third))
        self.assertEqual((upserted[1], upserted[3]), (first, second))
        self.assertEqual((membership['inputs'][4], membership['inputs'][1]), (first, second))
        with tempfile.TemporaryDirectory() as temporary:
            probe = Path(temporary) / STORAGE.name
            probe.write_text(STORAGE.read_text() + '\n' + (ENTRIES / 'placement.vive').read_text())
            placed, historical = collection_rows(probe, [
                {'inputs': [first, second, third]}, {'inputs': [12, 17, 27]},
            ], entry='placement')
            self.assertEqual(placed, {
                'status':'returned', 'words':[first,7,second,7,third,7],
                'allocation_attempts':1, 'elements_held':0, 'fault':None,
            })
            self.assertEqual((historical['status'], historical['words']), ('trap', []))
