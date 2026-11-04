"""Check the failure accounting and source-bound calculations in the Surface receiver."""
import unittest

from benchmarks.studies.surface import run


class SurfaceStudies(unittest.TestCase):
    def test_refused_provider_request_keeps_its_cost(self):
        result = run.agent_receipts(run.ROOT, None, None)
        stopped = [row for row in result['rows'] if row['study'] == 'resource-stopped-v2']
        self.assertEqual(len(stopped), 1)
        self.assertFalse(stopped[0]['accepted'])
        self.assertEqual(stopped[0]['stages'], ['provider-error'])
        self.assertEqual(stopped[0]['known_provider_tokens'], 12303)

    def test_free_policy_bound_charges_each_forwarding_client(self):
        from benchmarks.studies.surface.source_forms import module_forms
        class Words:
            @staticmethod
            def encode(text, *, disallowed_special):
                return text.split()

        result = module_forms(run.ROOT, 'outcome-products', {'words': Words()})
        for row in result['rows']:
            surface = row['arms']['surface-modular']
            policy = next(counts for path,counts in surface['files'].items() if path.endswith('/policy.vive'))
            for encoding, bound in row['fixed_cost_bound'].items():
                self.assertEqual(bound['surface_with_free_policy'], surface['tokens'][encoding]-policy[encoding])
                self.assertGreater(bound['surface_with_free_policy'], 0)


if __name__ == '__main__':
    unittest.main()
