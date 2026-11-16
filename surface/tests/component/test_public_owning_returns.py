"""Direct owning-return admission and independent boundary refusals."""
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tools import context
from surface.tests.component.test_consuming_variant_source import HERE, interface

PACKET = Path(__file__).resolve().parents[1]/'modules/public-owning-returns'
spec = importlib.util.spec_from_file_location('public_owning_return_sources', PACKET/'sources.py')
sources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sources)


class PublicOwningReturns(unittest.TestCase):
    @contextmanager
    def checked(self, client):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sources.materialize(root, client=client)
            provider = Provider.for_source(HERE/'provider.vive', interface())
            yield load(root/'client.vive', provider)

    def test_original_checked_boundary_remains_accepted(self):
        with self.checked(sources.contracts.client_source()) as checked:
            self.assertEqual(checked.api('run')['functions']['run']['result'], 'client.Score')
            self.assertEqual(checked.observation['providers']['writer_contract.flush_outcome']['callee'],
                             'flush_outcome')

    def test_explicit_direct_returns_keep_closed_scalar_entry(self):
        for kind in sources.ACCEPTED:
            with self.subTest(candidate=kind), self.checked(sources.client_source(kind)) as checked:
                self.assertEqual(checked.api('run')['functions']['run']['result'], 'client.Score')
                self.assertNotIn('resources', checked.api('run'))
                for mode in ('inline','shared'):
                    core, mappings = export(checked, 'run', calls=mode)
                    self.assertIn('call flush_outcome ', core)
                    self.assertTrue(mappings)

    def test_public_relay_keeps_nominal_source_only_api_and_native_refusal(self):
        with self.checked(sources.client_source('public-direct')) as checked:
            api = checked.api('relay')
            self.assertEqual(api['functions'], {'relay':dict(
                parameters=[['owner','writer_contract.Dirty']],
                result='writer_contract.WriteState', surface_only=True, access={'owner':'take'})})
            self.assertEqual(api['domains'], {'writer_contract.Code':[0,63]})
            self.assertEqual(set(api['resources']), {'writer_contract.Clean',
                'writer_contract.Dirty','writer_contract.Uncertain'})
            for mode in ('inline','shared'):
                with self.subTest(mode=mode), self.assertRaises(Diagnostic) as caught:
                    export(checked, 'relay', calls=mode)
                self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_private_finalizers_retain_their_defining_contract(self):
        with self.checked(sources.client_source()) as checked:
            selected = context.describe(checked, 'relay', dependencies=True)
            for owner, finalizer in sources.contracts.FINALIZERS.items():
                self.assertEqual(selected['resources']['writer_contract.'+owner]['trap_finalizer'],
                                 'writer_contract.'+finalizer)

    def test_forecast_refusals_remain_checked(self):
        for row in sources.REFUSED:
            client, contract = sources.refused_source(row)
            with tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                sources.materialize(root, client=client, contract=contract)
                provider = Provider.for_source(HERE/'provider.vive', interface())
                with self.subTest(candidate=row['id']), self.assertRaises(Diagnostic) as caught:
                    load(root/'client.vive', provider)
                codes = (row['code'],) if isinstance(row['code'],str) else row['code']
                self.assertIn(caught.exception.code, codes, str(caught.exception))

    def test_inferred_result_keeps_the_separate_resolved_refusal(self):
        row = next(r for r in sources.REFUSED if r['id'] == 'inferred-return')
        text, _ = sources.refused_source(row)
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(text):
                pass
        self.assertEqual((caught.exception.code, caught.exception.message),
                         ('S_UNSUPPORTED', 'an explicit return contract is required'))

    def test_incoming_sum_and_forwarding_stay_excluded(self):
        for name, helper in sources.EXCLUDED.items():
            with self.subTest(candidate=name), self.assertRaises(Diagnostic) as caught:
                with self.checked(sources.contracts.client_source()+'\n'+helper):
                    pass
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
            self.assertIn('separate Source carrier profile', caught.exception.message)

    def test_frozen_recipes_and_oracle_sources_remain_separate(self):
        # Materialize all future refusal recipes without asking the compiler to
        # define their expectations or counting current masking as qualification.
        for row in sources.REFUSED:
            with self.subTest(candidate=row['id']):
                client, contract = sources.refused_source(row)
                self.assertIn('w.flush_outcome(owner)', client)
                self.assertIn('module writer_contract;', contract)
                self.assertTrue(row['reason'])
        for name, _revision, count in sources.COHORTS:
            packet = json.loads((sources.PRIOR/name).read_text())
            self.assertEqual(len(packet['rows']), count)
        wire = json.loads((sources.PRIOR/'WIRE.json').read_text())
        self.assertEqual(tuple(row['words'][0] for row in wire['rows']), sources.WIRE_WORDS)
        self.assertEqual([row['cleanup'] for row in sources.TRANSFER],
                         ['writer_contract.drop_dirty', 'writer_contract.drop_dirty',
                          None, 'writer_contract.drop_uncertain'])
        self.assertEqual([row['flush'] for row in sources.TRANSFER], [0, 0, 1, 1])


if __name__ == '__main__':
    unittest.main()
