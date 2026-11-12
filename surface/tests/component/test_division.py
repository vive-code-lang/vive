"""Independent checked division Source contracts; no Core/provider subprocesses."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared

ROOT=Path(__file__).resolve().parents[3];HERE=ROOT/'surface/tests/numeric/division'


class CheckedDivision(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=json.loads((HERE/'CASES.json').read_text());cls.source=(HERE/'candidate.vive').read_text()

    def setUp(self):
        for name in ['Popen','run','check_output']:
            guard=patch.object(subprocess,name,side_effect=AssertionError('Source-only test launched process'))
            guard.start();self.addCleanup(guard.stop)
        guard=patch('surface.compiler.core_interface.read_projection',side_effect=AssertionError('Source-only test queried provider'))
        guard.start();self.addCleanup(guard.stop)

    def emit(self,checked,entry,style):
        return Emitter(checked).program_export(entry) if style=='inline' else emit_shared(checked,entry)

    def test_original_manual_cohorts_and_selected_unused_zero_discriminators(self):
        rows=self.cases['behaviors'];self.assertEqual(len(rows),28);self.assertEqual(len({r['id'] for r in rows}),28)
        self.assertEqual(len(self.cases['host_composition']['rows']),6)
        values={r['id']:r['expected'] for r in rows}
        self.assertEqual(values['D15-positive-unused-quotient-zero'],{'status':'ok','value':2})
        self.assertEqual(values['D16-positive-unused-remainder-zero'],{'status':'ok','value':4})
        self.assertEqual(values['D17-positive-selected-quotient-zero'],{'status':'trap'})
        self.assertEqual(values['D18-positive-selected-remainder-zero'],{'status':'trap'})
        self.assertEqual(values['D28-short-circuit-skips-zero'],{'status':'ok','value':True})

    def test_exact_api_wire_and_fingerprint_remain_the_existing_contract(self):
        api=Checked(self.source).api('quotient');self.assertEqual(api,self.cases['api_quotient_literal'])
        schema={key:value for key,value in api.items() if key!='fingerprint'}
        self.assertEqual(api['fingerprint'],hashlib.sha256(json.dumps(schema,sort_keys=True,separators=(',',':')).encode()).hexdigest())
        self.assertEqual(api['domains'],{'Word':[0,'18446744073709551615']})

    def test_private_numeric_input_inference_matches_explicit_signature(self):
        inferred=Checked(self.source);explicit=Checked(self.source.replace('divide(a,b)->Word','divide(a:Word,b:Word)->Word'))
        self.assertEqual([t.root().name for t in inferred.functions['divide'].parameter_types],['Word','Word'])
        self.assertEqual(inferred.api('quotient'),explicit.api('quotient'))
        for style in ['inline','shared']:
            self.assertEqual(self.emit(inferred,'quotient',style)[0],self.emit(explicit,'quotient',style)[0])

    def test_both_lowerers_emit_distinct_fresh_divmod_results_and_bounded_maps(self):
        checked=Checked(self.source)
        for entry in self.cases['entries']:
            for style in ['inline','shared']:
                with self.subTest(entry=entry,style=style):
                    core,mapping=self.emit(checked,entry,style);self.assertTrue(mapping)
                    self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
                    sites=re.findall(r'(?m)^\s*divmod\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s+',core)
                    self.assertTrue(sites)
                    for q,r,a,b in sites:
                        self.assertNotEqual(q,r);self.assertNotIn(q,[a,b]);self.assertNotIn(r,[a,b])

    def test_nonconstant_left_with_literal_zero_is_admitted(self):
        checked=Checked(self.source)
        for entry in ['literal_quotient','literal_remainder']:
            for style in ['inline','shared']:
                core,_=self.emit(checked,entry,style)
                self.assertRegex(core,r'(?m)^\s*divmod\s+\S+\s+\S+\s+\S+\s+0\s+')
        # Actual trap-after-evaluation is established separately, not by this text check.

    def test_frozen_refusal_codes_preserve_constant_and_nominal_boundaries(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:Checked(row['source_text'])
            self.assertEqual(caught.exception.code,row['proposed_code'])

    def test_constant_selected_results_ignore_unused_physical_zero(self):
        for row in self.cases['source_only_constants']:
            with self.subTest(case=row['id']):
                checked=Checked(row['source_text'])
                for style in ['inline','shared']:
                    core,mapping=self.emit(checked,'run',style)
                    self.assertTrue(mapping);self.assertIn(str(row['expected_constant']),core)

    def test_inline_host_operands_keep_original_authority_and_once_authored_sites(self):
        metadata=json.loads((ROOT/'surface/tests/host-fields/captures/provider-interface.json').read_text())
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'source.vive';path.write_text((HERE/'host.vive').read_text())
            library=CoreLibrary.for_source(ROOT/'surface/tests/host-fields/captures/provider.vive',deepcopy(metadata),Path(directory))
            checked=load(path,library,source_profile=SourceProfile.READONLY_BYTES)
            for entry,shape in self.cases['host_composition']['entries'].items():
                api=checked.api(entry)
                self.assertEqual(api['functions'][entry],{'parameters':[['store',{'host':'Store'}],['n','Word']],
                    'result':shape['result'],'access':{'store':'view'}})
                self.assertEqual([h['name'] for h in api['hosts']],['Store','Row','Twin'])
                for style in ['inline','shared']:
                    core,mapping=self.emit(checked,entry,style);self.assertTrue(mapping)
                    for field in ['Store.child','Store.rows','Row.value','Store.mirrors','Twin.value']:
                        self.assertEqual(core.count(field),1)
                    self.assertIn('divmod ',core);self.assertIn('clear ',core)


if __name__=='__main__':unittest.main()
