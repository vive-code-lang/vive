"""Potentially owning inputs retain linearity even in empty/scalar-only arms."""
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/modules/optional-owning-consumers'
PROVIDER=ROOT/'surface/tests/libraries/variant-results/provider.vive'


def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    result=importlib.util.module_from_spec(spec);spec.loader.exec_module(result);return result


sources=module('optional_owner_sources',PACKET/'sources.py')
public=module('optional_owner_public',PACKET/'public.py')


class OptionalOwningConsumers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result=subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',PROVIDER],
                              capture_output=True,text=True,check=True)
        cls.provider=Provider.for_source(PROVIDER,json.loads(result.stdout)['interface'])

    def checked(self,source):
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'tickets.vive';path.write_text(source)
            return load(path,self.provider)

    def test_both_guard_placements_and_refinements_admit_exact_consumers(self):
        for placement in ('before','after'):
            for bad in (False,True):
                for treatment in ('control','candidate'):
                    with self.subTest(placement=placement,bad=bad,treatment=treatment):
                        checked=self.checked(sources.source(ROOT,treatment,placement,bad_scalar=bad))
                        for mode in ('inline','shared'):
                            core,mappings=export(checked,'receive',calls=mode)
                            self.assertTrue(core);self.assertTrue(mappings)
                        if treatment=='candidate':
                            self.assertEqual(checked.functions['finish']['access'],{'held':'take'})

    def test_optional_public_schema_is_closed_and_has_no_native_owning_entry(self):
        for placement in ('before','after'):
            with self.subTest(placement=placement):
                checked=self.checked(public.expose(sources.source(ROOT,'candidate',placement)))
                api=checked.api('finish');fn=api['functions']['finish']
                self.assertEqual(fn['parameters'],[['held','tickets.Delivery'],['number','tickets.Value']])
                self.assertTrue(fn['surface_only']);self.assertEqual(fn['access'],{'held':'take'})
                self.assertEqual(api['sums']['tickets.Delivery'],
                    [['Empty',[]],['Granted',['tickets.Ticket']],['Denied',['tickets.Value']]])
                self.assertEqual(set(api['resources']),{'tickets.Ticket'})
                for mode in ('inline','shared'):
                    with self.assertRaises(Diagnostic) as caught:export(checked,'finish',calls=mode)
                    self.assertEqual(caught.exception.code,'S_ENTRY')
                    export(checked,'receive',calls=mode)

    def test_empty_possible_inputs_do_not_permit_copy_or_multiple_owners(self):
        original=sources.source(ROOT,'candidate')
        positives={'single-move-positive','all-scalar-value-positive'}
        for row in json.loads((PACKET/'NEIGHBORS.json').read_text())['rows']:
            if row['id']=='native-helper-entry':continue
            source=original
            if 'replace' in row:
                old,new=row['replace'];self.assertEqual(source.count(old),1);source=source.replace(old,new,1)
            source+=row.get('append','')
            with self.subTest(case=row['id']):
                if row['id'] in positives:self.checked(source)
                else:
                    with self.assertRaises(Diagnostic) as caught:self.checked(source)
                    self.assertIn(caught.exception.code,('S_RESOURCE','S_UNSUPPORTED','S_INFERENCE'))

    def test_all_scalar_sum_cannot_select_an_owning_take_convention(self):
        original=sources.source(ROOT,'candidate')
        extra='''\nsum Copyable { Empty, Denied(Value) }
bad(take held:Copyable)->Value { return 0; }
'''
        with self.assertRaises(Diagnostic) as caught:self.checked(original+extra)
        self.assertIn(caught.exception.code,('S_RESOURCE','S_UNSUPPORTED'))


if __name__=='__main__':unittest.main()
