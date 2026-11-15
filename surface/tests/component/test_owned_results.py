"""Result descriptors over completed factory Source with synthetic provider data."""
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace
import subprocess
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Checked
from surface.compiler.model import ResultType, SumType
from surface.compiler.owned_results import definitions, describe
from surface.tests.component.test_collection_instances import provider

SOURCE = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/factories/source.vive'


class OwnedResults(unittest.TestCase):
    def setUp(self):
        for name in ('Popen', 'run', 'check_output'):
            guard = patch.object(subprocess, name, side_effect=AssertionError('Source-only control'))
            guard.start()
            self.addCleanup(guard.stop)
        self.model = Checked(SOURCE.read_text(), provider())

    def test_exact_product_and_error_identity_without_registry_or_flag_changes(self):
        model = self.model
        registries = {name: dict(getattr(model, name)) for name in
                      ('owned_records', 'domains', 'resources', 'records', 'functions', 'externals')}
        before = dict(vars(model))
        kinds = [ResultType('Bundle', error) for error in ('Code', 'Meta', 'Bool')]
        selected = describe(model, kinds)
        self.assertEqual(set(selected), set(kinds))
        for kind, value in selected.items():
            self.assertEqual(value.kind, kind)
            self.assertIs(value.product, model.owned_records['Bundle'])
            self.assertEqual(value.kind.err, kind.err)
        self.assertEqual(vars(model), before)
        for name, contents in registries.items():
            self.assertEqual(getattr(model, name), contents)

    def test_nonresults_unknown_products_and_nonscalar_errors_refuse(self):
        bad = ['Bundle', SumType('Reply', (('Ok', ('Bundle',)),)),
               ResultType('Numbers', 'Code'), ResultType('Missing', 'Code'),
               ResultType('Bundle', 'Numbers'), ResultType('Bundle', 'Bundle'),
               ResultType('Bundle', 'Missing'), ResultType('Bundle', ResultType('Wide', 'Code'))]
        for kind in bad:
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                describe(self.model, [kind])

    def test_allocation_reserves_source_provider_product_names_and_is_order_independent(self):
        model = self.model
        model.domains['owned_factory_candidate.OwnedResultSurface0'] = (0, 0)
        model.library.provider.interface['nominals'].append({'name': 'OwnedResultSurface1'})
        model.library.provider.interface['procedures'].append({'name': 'OwnedResultSurface2'})
        model.owned_records['Bundle'] = replace(model.owned_records['Bundle'], core_name='OwnedResultSurface3')
        kinds = [ResultType('Bundle', error) for error in ('Code', 'Bool', 'Meta')]
        forward = describe(model, kinds)
        self.assertEqual(forward, describe(model, [*reversed(kinds), kinds[0]]))
        self.assertEqual({v.core_name for v in forward.values()},
                         {'OwnedResultSurface4', 'OwnedResultSurface5', 'OwnedResultSurface6'})

    def test_prebody_projection_needs_no_ownership_flag_and_definitions_keep_typed_payload(self):
        # Synthetic pre-body projection of real Checked data; no admission flag is forged.
        prebody = SimpleNamespace(**{k: v for k, v in vars(self.model).items() if k not in ('_ownership_validated', 'owned_results')})
        kind = ResultType('Bundle', 'Bool')
        selected = describe(prebody, [kind])
        self.assertFalse(hasattr(prebody, '_ownership_validated'))
        self.assertNotIn('owned_results', vars(prebody))
        self.assertEqual(definitions(prebody), [])
        prebody.owned_results = selected
        value = selected[kind]
        self.assertEqual(definitions(prebody),
                         [f'private variant {value.core_name} = Ok value:{value.product.core_name} | Err error:word'])
        self.assertEqual(value.product.owner_nominal, 'Numbers')
        self.assertEqual(value.product.source_singletons, (0, 0))


if __name__ == '__main__':
    unittest.main()
