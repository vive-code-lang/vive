"""Exact pure scalar sites preserve already-admitted ordinary duty lists."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/resources/ordinary-duty-matches'
CASES=json.loads((PACKET/'CASES.json').read_text())
FENCES=json.loads((PACKET/'FENCES.json').read_text())


class OrdinaryDutyMatches(unittest.TestCase):
    # Reuse provider snapshots and actual Core admission, without inheriting or
    # duplicating the earlier cohort's unittest methods.
    core_admits=previous.UnchangedScalarMatch.core_admits
    provider=previous.UnchangedScalarMatch.provider

    def test_both_frozen_actors_preserve_API_and_actual_Core_for_both_entries(self):
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory);library=self.provider(ROOT/CASES['provider'],directory)
            for treatment,file in CASES['treatments'].items():
                checked=load(PACKET/file,library)
                for entry in ('run2','run3'):
                    with self.subTest(treatment=treatment,entry=entry):
                        literal=CASES['api_literal']
                        api={**literal,'functions':{entry:literal['functions'][entry]}}
                        fingerprint=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':')).encode()).hexdigest()
                        self.assertEqual(checked.api(entry),dict(api,fingerprint=fingerprint))
                        for mode in ('inline','shared'):
                            core,mapping=export(checked,entry,calls=mode);self.assertTrue(mapping)
                            path=directory/f'{treatment}-{entry}-{mode}.vive'
                            path.write_text(core);self.core_admits(path)

    def test_original_scalar_site_fences_preserve_named_successor_adoptions(self):
        frozen=json.loads((ROOT/FENCES['scalar_site_fences']['fixture']).read_text())
        expected={r['id']:r['expected_code'] for r in frozen['rows'] if r['id'] not in ('two-live-ordinary-duties','scoped-live-policy')}
        retained={r['id']:r['expected_code'] for r in FENCES['scalar_site_fences']['rows'] if r['id']!='scoped-live-policy'}
        self.assertEqual(retained,expected)
        self.assertEqual(len(retained),8)
        self.assertTrue(all(r['expected']=='refuse' for r in FENCES['scalar_site_fences']['rows']))
        # The original cohort test executes every exact control/candidate with
        # its row-specific providers and the explicit ordinary/scoped adoptions.

    def test_owner_helpers_preserve_lifo_across_arbitrary_stack_sizes(self):
        spec=FENCES['ordinary_profile_fences'];neighbors=ROOT/spec['fixture']
        rows=json.loads(neighbors.read_text())['negative']
        expected=['five-live-owners','wrong-order-outer-close','copy-live-owner',
                  'double-close-d','two-owner-helper','two-owner-provider-call','count-two-owners']
        self.assertEqual(spec['ids'],expected)
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory);providers={}
            for ident in expected:
                row=next(r for r in rows if r['id']==ident)
                with self.subTest(case=ident):
                    path=neighbors.parent/row['provider']
                    if path not in providers:providers[path]=self.provider(path,directory)
                    if ident=='count-two-owners':
                        # This exact old row was already adopted by count-four;
                        # ordinary-list matches do not change its count profile.
                        adoption=json.loads((ROOT/'surface/tests/resources/count-four/ADOPTION.json').read_text())
                        self.assertEqual((neighbors.parent/row['source']).read_text(),adoption['original_source'])
                    if ident in {'count-two-owners','five-live-owners','two-owner-helper','two-owner-provider-call'}:
                        checked=load(neighbors.parent/row['source'],providers[path])
                        entry = 'run4' if ident == 'five-live-owners' else 'probe'
                        for mode in ('inline','shared'):
                            core,_=export(checked,entry,calls=mode)
                            emitted=directory/(ident+'-'+mode+'.vive')
                            emitted.write_text(core);self.core_admits(emitted)
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        load(neighbors.parent/row['source'],providers[path])
                    self.assertEqual(caught.exception.code,row['expected_diagnostic'])
                    self.assertNotEqual(caught.exception.code,'S_SYNTAX')


if __name__=='__main__':unittest.main()
