"""Every frozen byte mistake has one small, admitted-program edit."""
import importlib
import json
from pathlib import Path
import unittest

from surface.tests.native import Provider, check, export
from surface.tests.fixtures.providers import byte_interface as interface, BYTE_PROVIDER as PROVIDER

mutations=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.mutations')
HERE=Path(__file__).parents[1]/'libraries/borrowed-bytes/av1'


class ByteMutations(unittest.TestCase):
    def test_all_six_edits_construct_for_all_six_source_forms(self):
        source=(HERE/'program.vive').read_text()
        for storage in ('ordinary','temporary','lazy'):
            for strategy in ('inline','shared'):
                for case in json.loads((HERE/'mutations.json').read_text())['cases']:
                    with self.subTest(storage=storage,strategy=strategy,mutation=case['id']):
                        provider=PROVIDER if case['provider']=='real' else HERE/'invalid-kind.vive'
                        checked=check(source,Provider(provider,interface(),experimental_word_outcomes=True,experimental_byte_views=True))
                        options=dict(temporary_outputs=storage!='ordinary',lazy_locals=storage=='lazy')
                        text,_=(export(checked, case['entry'], **options) if strategy=='inline'
                                else export(checked, case['entry'], **options, calls="shared"))
                        changed=mutations.mutate(text,case['id'])
                        self.assertNotEqual(text,changed)
                        self.assertEqual(text.count('call av1_sized_obu_header '),changed.count('call av1_sized_obu_header '))
                        self.assertEqual(text.count('return ok'),changed.count('return ok'))
                        self.assertEqual(text.count('return err'),changed.count('return err'))


if __name__=='__main__':unittest.main()
