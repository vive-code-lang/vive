import json
from pathlib import Path
import unittest

from experiments.defra_compare_duplicate_roles import compare


RESULTS = Path(__file__).resolve().parents[1] / 'docs/vive/results'


class DuplicateRoles(unittest.TestCase):
    def setUp(self):
        self.go, self.rust = [json.loads((RESULTS / name).read_bytes()) for name in (
            'defradb-duplicate-label-20261211.json', 'defradb-rust-duplicate-label-20261211.json')]

    def test_engine_local_ids_and_unordered_reads(self):
        # Relabel all observed Rust roles. The raw dump remains the producer's evidence;
        # this comparator consumes only the published logical/physical row summaries.
        for stage, rows in self.rust['reads'].items():
            for row in rows:
                row['_docID'] = 'local:' + row['_docID']
            if stage != 'second-reopen-ordered':
                rows.reverse()
        for stop in self.rust['closed_store_observations'].values():
            for row in stop['active']:
                row['id'] = 'local:' + row['id']
            stop['active'].reverse()
        compare(self.go, self.rust)

    def test_consistent_wrong_physical_results_still_fail(self):
        for rows in (self.go['active_postings']['first-stop'],
                     self.rust['closed_store_observations']['first-stop']['active']):
            rows[1] = rows[0].copy()
        with self.assertRaisesRegex(ValueError, 'wrong persisted roles'):
            compare(self.go, self.rust)

    def test_reordered_final_query_fails_even_on_both_engines(self):
        for report in (self.go, self.rust):
            report['reads']['second-reopen-ordered'].reverse()
        with self.assertRaisesRegex(ValueError, 'second-reopen-ordered'):
            compare(self.go, self.rust)

    def test_later_logical_id_swap_is_not_a_rename(self):
        self.go['reads']['second-reopen-after'][0]['_docID'] = self.go['reads']['second-reopen-shared'][0]['_docID']
        with self.assertRaisesRegex(ValueError, 'creation identity changed'):
            compare(self.go, self.rust)

    def test_crossed_physical_roles(self):
        left, right = self.rust['closed_store_observations']['second-stop']['active']
        left['id'], right['id'] = right['id'], left['id']
        with self.assertRaisesRegex(ValueError, 'second-stop: wrong persisted roles'):
            compare(self.go, self.rust)

    def test_unmatched_registration_and_incomplete_dump(self):
        for target, key, new, reason in ((self.rust, 'corpus_revision', 'different', 'corpus revision'),
                                          (self.rust, 'status', 'partial', 'incomplete observation'),
                                          (self.rust['closed_store_observations']['first-stop'], 'dump_exit', 2,
                                           'unsuccessful dump')):
            with self.subTest(key=key):
                old, target[key] = target[key], new
                with self.assertRaisesRegex(ValueError, reason):
                    compare(self.go, self.rust)
                target[key] = old
