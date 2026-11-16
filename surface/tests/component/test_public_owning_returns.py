"""Preserve today's carrier-return refusal; future semantics remain frozen data."""
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, load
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

    def test_first_authored_return_refusal_is_preserved(self):
        for kind in sources.ACCEPTED:
            text = sources.client_source(kind)
            with self.subTest(candidate=kind), self.assertRaises(Diagnostic) as caught:
                with self.checked(text):
                    pass
            error = caught.exception
            self.assertEqual((error.code, error.message), sources.CURRENT_REFUSAL)
            declaration = next(i for i, line in enumerate(text.splitlines(), 1)
                               if line.startswith(('relay(', 'pub relay(')))
            self.assertEqual(error.token.line, declaration)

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
