"""Mutation controls must alter only the intended result transfer or guard."""
import importlib
import json
from pathlib import Path
import unittest

from surface.tests.native import Provider, check, export
from surface.tests.component.test_structured_library_calls import interface

mutations = importlib.import_module('surface.tests.libraries.multi-output.mutations')
HERE = Path(__file__).parents[1]/'libraries/multi-output'


class StructuredWordMutations(unittest.TestCase):
    def test_all_four_controls_construct_for_every_storage_and_call_form(self):
        for storage in ('ordinary','temporary','lazy'):
            for strategy in ('inline','shared'):
                for kind,(entry,inputs) in mutations.MUTANTS.items():
                    with self.subTest(storage=storage,strategy=strategy,mutation=kind):
                        checked=check((HERE/'program.vive').read_text(),
                            Provider(HERE/'provider.vive',interface(),experimental_word_outcomes=True))
                        opts=dict(temporary_outputs=storage!='ordinary',lazy_locals=storage=='lazy')
                        text,_=(export(checked, entry, **opts) if strategy=='inline'
                                else export(checked, entry, **opts, calls="shared"))
                        changed=mutations.mutate(text,kind)
                        self.assertNotEqual(changed,text)
                        self.assertEqual(changed.count('call triple '),text.count('call triple '))
                        self.assertEqual(changed.count('return err'),text.count('return err'))
                        self.assertEqual(changed.count('return ok'),text.count('return ok'))
                        literals=json.loads((HERE/'cases.json').read_text())
                        self.assertIn(kind,literals['admitted_mutations'])
                        self.assertTrue(any(c['entry']==entry and c['inputs']==inputs for c in literals['cases']))


if __name__=='__main__':unittest.main()
