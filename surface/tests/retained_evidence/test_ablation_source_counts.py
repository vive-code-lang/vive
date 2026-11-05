"""Retained source-account arithmetic; no tokenizer or runtime invocation."""
from fractions import Fraction
import json
from pathlib import Path
import unittest


class RetainedAblationCounts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[3] / 'docs/research/results/host-ordering-ablation/source-tokens.json'
        cls.data = json.loads(path.read_text())

    def test_qualified_scope_keeps_negative_complete_result_visible(self):
        d=self.data; self.assertTrue(d['measurements_released'])
        self.assertEqual(d['qualifications']['validators']['controlled']['Reference'],158)
        m=d['measurements']; paired=m['scopes']['paired_policy_and_Count_actual_files']
        self.assertEqual(paired['totals']['A3']['tokens'],{'cl100k_base':1541,'o200k_base':1558})
        self.assertEqual(paired['totals']['Core_A']['tokens'],{'cl100k_base':1466,'o200k_base':1471})
        for enc in ('cl100k_base','o200k_base'):
            self.assertGreater(paired['totals']['A3']['tokens'][enc],paired['totals']['Core_A']['tokens'][enc])
        self.assertFalse(m['scopes']['actual_primary_loaded_closure']['cross_language_ratios_released'])
        self.assertEqual(m['target_attainment'],'not-assessed');self.assertEqual(m['reuse_extrapolation'],'not-performed')

    def test_all_totals_and_exact_fractions_follow_retained_file_sets(self):
        m=self.data['measurements']
        for scope in m['scopes'].values():
            for total in scope['totals'].values():
                for enc,value in total['tokens'].items():
                    self.assertEqual(value,sum(m['files'][name]['tokens'][enc] for name in total['files']))
            for arm,encodings in scope['fractions'].items():
                for enc,ratios in encodings.items():
                    actual=Fraction(scope['totals']['Core_A']['tokens'][enc],scope['totals'][arm]['tokens'][enc])
                    stored=ratios['Core_over_Surface']
                    self.assertEqual(actual,Fraction(stored['reduced_numerator'],stored['reduced_denominator']))
                    self.assertEqual((stored['numerator'],stored['denominator']),
                        (scope['totals']['Core_A']['tokens'][enc],scope['totals'][arm]['tokens'][enc]))

    def test_markers_and_full_wrappers_are_charged(self):
        m=self.data['measurements'];s=m['scopes']['paired_policy_and_Count_actual_files']['totals']
        self.assertEqual(s['A0M']['files'],['L0M','Q0','W','P','H'])
        self.assertEqual(s['A3']['files'],['L3','W3','P','H'])
        self.assertEqual(m['files']['W']['tokens'],m['files']['W3']['tokens'])
        self.assertEqual(m['files']['Q0']['tokens'],{'cl100k_base':3,'o200k_base':3})


if __name__=='__main__':unittest.main()
