"""Frozen leading field-capture controls, with no provider/tool execution."""
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
from surface.tools import context

ROOT=Path(__file__).resolve().parents[3]
HERE=ROOT/'surface/tests/host-fields/captures'


def source_for(row):
    text=(HERE/row['source']).read_text()
    for old,new in row.get('replace_once',[]):
        if text.count(old)!=1:raise ValueError('literal Source replacement must match once')
        text=text.replace(old,new)
    return text+row.get('append','')


class HostCaptures(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=json.loads((HERE/'CASES.json').read_text())
        cls.interface=json.loads((HERE/'provider-interface.json').read_text())

    def setUp(self):
        for name in ('Popen','run','check_output'):
            guard=patch.object(subprocess,name,side_effect=AssertionError('Source-only control launched process'))
            guard.start();self.addCleanup(guard.stop)
        guard=patch('surface.compiler.core_interface.read_projection',side_effect=AssertionError('Source control queried provider'))
        guard.start();self.addCleanup(guard.stop)

    @contextmanager
    def checked(self,text,metadata=None):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'source.vive').write_text(text)
            library=CoreLibrary.for_source(HERE/'provider.vive',deepcopy(self.interface if metadata is None else metadata),root)
            yield load(root/'source.vive',library,source_profile=SourceProfile.READONLY_BYTES)

    def test_manual_values_and_descriptor_not_deep_snapshot_forecasts(self):
        self.assertEqual([r['expected']['value'] for r in self.cases['behaviors']],
                         [4,35,None,None,None,9,None,None,1,3,9,None,8,6])
        self.assertEqual([r['expected']['value'] for r in self.cases['native_only_effect_controls']],[16,10])
        self.assertEqual(len(self.cases['refused']),12)
        self.assertEqual(len(self.cases['authority_controls']),2)
        self.assertEqual(len(self.cases['source_controls']),2)

    def test_selected_api_and_json_context_do_not_expose_local_capture_types(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            for entry in self.cases['entries']:
                api=checked.api(entry)
                self.assertEqual(api['domains'],{'Wide':[0,63]})
                self.assertEqual(api['functions'][entry]['parameters'],[['store',{'host':'Store'}],['n','Wide']])
                self.assertEqual(api['functions'][entry]['result'],'Wide')
                self.assertEqual([r['name'] for r in api['hosts']],['Store','Row','Twin'])
                view=context.describe(checked,entry,dependencies=True)
                self.assertEqual([r['name'] for r in view['hosts']],['Store','Row','Twin'])
                self.assertIsInstance(json.dumps(view),str)

    def test_both_emitters_keep_capture_types_maps_and_once_selected_root(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            for entry in self.cases['entries']:
                for style in ['inline','shared']:
                    with self.subTest(entry=entry,style=style):
                        core,mapping=Emitter(checked).program_export(entry) if style=='inline' else emit_shared(checked,entry)
                        self.assertTrue(mapping)
                        self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
                        if entry=='child':self.assertIn(':Row',core)
                        else:self.assertIn(':slice.Row',core)
                        if entry=='run':self.assertEqual(core.count('Store.rows'),1)
                        if entry=='selected':self.assertEqual(core.count('Store.rows'),2)

    def test_pair_clears_capture_slots_in_reverse_order_on_a_settlement_path(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            for style in ['inline','shared']:
                core,_=Emitter(checked).program_export('pair') if style=='inline' else emit_shared(checked,'pair')
                rows=re.findall(r'(?m)^\s*field\s+(\S+)\s+\S+\s+Store\.rows\s*$',core)
                mirrors=re.findall(r'(?m)^\s*field\s+(\S+)\s+\S+\s+Store\.mirrors\s*$',core)
                self.assertEqual(len(rows),1);self.assertEqual(len(mirrors),1)
                # Actual Core admission/runtime separately checks every continuation.
                self.assertRegex(core,r'clear '+re.escape(mirrors[0])+r'\s+clear '+re.escape(rows[0]))
                self.assertNotRegex(core,r'(?m)^\s*set\s+(?:'+re.escape(rows[0])+'|'+re.escape(mirrors[0])+r')\s+0\s*$')

    def test_frozen_scope_copy_escape_and_initializer_refusals_keep_codes(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:
                with self.checked(source_for(row)):pass
            # Indexed initialization is promoted separately; this original full
            # recipe still indexes its selected Row as a slice afterwards.
            expected = 'S_TYPE' if row['id'] == 'N03-indexed-initializer' else row['proposed_code']
            self.assertEqual(caught.exception.code,expected)

    def test_missing_or_malformed_schema_cannot_initialize_a_capture(self):
        for row in self.cases['authority_controls']:
            data=deepcopy(self.interface)
            target='Row' if row['id'].startswith('A01') else 'Store'
            nominal=next(n for n in data['nominals'] if n['name']==target)
            if row['id'].startswith('A01'):data['nominals'].remove(nominal)
            else:nominal['hostView']=1
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:
                with self.checked((HERE/row['source']).read_text(),data):pass
            self.assertEqual(caught.exception.code,row['proposed_code'])

    def test_grouped_field_chain_and_string_slice_are_source_only_positives(self):
        for row in self.cases['source_controls']:
            with self.subTest(case=row['id']),self.checked((HERE/row['source']).read_text()) as checked:
                self.assertIsInstance(json.dumps(context.describe(checked,'run',dependencies=True)),str)
                for style in ['inline','shared']:
                    core,_=Emitter(checked).program_export('run') if style=='inline' else emit_shared(checked,'run')
                    self.assertIn('clear ',core)
        # No separate native field-chain/slice.str-capture claim follows.

    def test_standalone_word_transport_still_refuses_host_roots(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            with self.assertRaises(Diagnostic) as caught:Emitter(checked).program('run',[])
            self.assertEqual(caught.exception.code,'S_VIEW')


if __name__=='__main__':unittest.main()
