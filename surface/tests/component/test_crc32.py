"""Independent CRC composition contracts; no target/provider subprocesses."""
import hashlib
import json
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch
from surface.tests.native import Diagnostic, declarations, export, request
from surface.tests.component.test_helper_windows import checked as checked_bytes

ROOT=Path(__file__).resolve().parents[3]
HERE=ROOT/'surface/tests/algorithms/crc32'

class CRC32(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=json.loads((HERE/'CASES.json').read_text())

    def setUp(self):
        # Start the Source compiler before forbidding provider/Core/native subprocesses.
        request('lex', path='<source>', source='')
        for name in ['Popen','run','check_output']:
            guard=patch.object(subprocess,name,side_effect=AssertionError('Source-only test launched process'))
            guard.start();self.addCleanup(guard.stop)
        guard=patch('surface.tools.core_interface.read_projection',side_effect=AssertionError('queried provider'))
        guard.start();self.addCleanup(guard.stop)

    def source(self):return (HERE/'candidate.vive').read_text()
    def emit(self,value,entry,style):
        return export(value, entry, calls=style)

    def test_independent_original_library_values_and_manual_window_traps(self):
        rows=self.cases['lawful_window_cases'];self.assertEqual(len(rows),16)
        self.assertEqual(len({r['id'] for r in rows}),16)
        byid={r['id']:r for r in rows}
        self.assertEqual(byid['C02-standard']['expected_words'],[1,3421780262])
        for identity in ['C01-empty-whole','C11-empty-window-start','C12-empty-window-end','C13-empty-parent-window']:
            self.assertEqual(byid[identity]['expected_words'],[1,0])
        self.assertEqual(sum(r['expected']['status']=='trap' for r in rows),3)
        for row in rows:
            if row['expected']['status']=='trap':
                self.assertEqual(row['expected_words'],[]);self.assertIsNone(row['oracle_selected_hex'])
        self.assertNotEqual(byid['C06-asymmetric']['expected_words'],byid['C07-asymmetric-reordered']['expected_words'])

    def test_scripted_ordinary_errors_are_distinct_from_empty_checksum(self):
        rows=self.cases['scripted_provider_refusals'];self.assertEqual(len(rows),2)
        for row in rows:
            self.assertEqual(row['expected'],{'status':'ok','reply':'Err','value':None})
            self.assertEqual(row['expected_words'],[0,0]);self.assertIn('not a stdlib',row['scope'])

    def test_interface_only_fixture_parses_without_algorithm(self):
        decls = declarations((HERE/'entry-contract.vive').read_text())
        self.assertEqual({name for name, d in decls.items() if d['kind'] == 'function'},{'whole','window','read_first','read_size'})

    def test_selected_api_exact_public_sum_domains_and_view_authority(self):
        value=checked_bytes(self.source())
        for entry,expected in self.cases['api_literals'].items():
            self.assertEqual(value.api(entry),expected)
            contract={k:v for k,v in expected.items() if k!='fingerprint'}
            self.assertEqual(hashlib.sha256(json.dumps(contract,sort_keys=True,separators=(',',':')).encode()).hexdigest(),expected['fingerprint'])

    def test_both_requested_routes_emit_checked_frame_maps_with_no_native_policy_delegate(self):
        value=checked_bytes(self.source())
        for entry in ['whole','window']:
            for style in ['inline','shared']:
                with self.subTest(entry=entry,style=style):
                    core,mapping=self.emit(value,entry,style)
                    self.assertTrue(mapping);self.assertTrue(core)
                    self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
                    self.assertNotIn('crc32_ieee_update',core)
                    self.assertNotIn('crc32_ieee_step8',core)

    def test_nonview_Bytes_and_outside_Count_constants_remain_refused(self):
        for source,code in [
            ('module bad; pub domain N=0..9; pub run(input:Bytes)->N{return 0;}','S_VIEW'),
            ('module bad; pub domain Count=0..4294967295; pub run(n:Count)->Count{return 4294967296;}','S_CONSTANT')]:
            with self.subTest(code=code),self.assertRaises(Diagnostic) as error:checked_bytes(source)
            self.assertEqual(error.exception.code,code)

if __name__=='__main__':unittest.main()
