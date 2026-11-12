"""Independent frozen indexed-capture Source controls; never launch providers."""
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
HERE=ROOT/'surface/tests/host-fields/captures/indexed'
PARENT=HERE.parent


def source_for(row):
    text=(HERE/row['source']).read_text()
    for old,new in row.get('replace_once',[]):
        if text.count(old)!=1:raise ValueError('Source recipe must match once')
        text=text.replace(old,new,1)
    return text+row.get('append','')


class IndexedHostCaptures(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=json.loads((HERE/'CASES.json').read_text())
        cls.interface=json.loads((PARENT/'provider-interface.json').read_text())
        cls.two_index=json.loads((HERE/'two-index-interface.json').read_text())

    def setUp(self):
        for name in ('Popen','run','check_output'):
            guard=patch.object(subprocess,name,side_effect=AssertionError('Source-only test launched process'))
            guard.start();self.addCleanup(guard.stop)
        guard=patch('surface.compiler.core_interface.read_projection',side_effect=AssertionError('Source test queried provider'))
        guard.start();self.addCleanup(guard.stop)

    @contextmanager
    def checked(self,text,metadata=None):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'source.vive').write_text(text)
            library=CoreLibrary.for_source(PARENT/'provider.vive',deepcopy(self.interface if metadata is None else metadata),root)
            yield load(root/'source.vive',library,source_profile=SourceProfile.READONLY_BYTES)

    def emit(self,checked,entry,style):
        return Emitter(checked).program_export(entry) if style=='inline' else emit_shared(checked,entry)

    def test_frozen_manual_values_partial_initialization_and_effect_forecasts(self):
        self.assertEqual([r['expected']['value'] for r in self.cases['behaviors']],
                         [4,35,None,None,None,None,9,None,None,None,None,None,14,None,None,None])
        self.assertEqual([r['expected']['value'] for r in self.cases['native_only_effect_controls']],[10,14])
        self.assertEqual(len(self.cases['refused']),10)
        self.assertEqual(self.cases['behaviors'][5]['expected_capture_trace'],[])
        self.assertEqual(self.cases['behaviors'][7]['expected_capture_trace'],['Store.rows','Store.mirrors','Store.rows'])
        self.assertEqual(self.cases['behaviors'][13]['expected_capture_trace'],['Store.child','Store.rows','Store.mirrors'])

    def test_selected_api_and_json_context_keep_only_original_host_root_boundary(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            for entry in self.cases['entries']:
                api=checked.api(entry)
                self.assertEqual(api['module'],'indexed_captures')
                self.assertEqual(api['domains'],{'Wide':[0,63]})
                self.assertEqual(api['functions'],{entry:{'parameters':[['store',{'host':'Store'}],['n','Wide']],
                    'result':'Wide','access':{'store':'view'}}})
                self.assertEqual([h['name'] for h in api['hosts']],['Store','Row','Twin'])
                view=context.describe(checked,entry,dependencies=True)
                self.assertEqual([h['name'] for h in view['hosts']],['Store','Row','Twin'])
                self.assertIsInstance(json.dumps(view),str)

    def test_both_emitters_preserve_typed_slots_maps_and_initializer_callback_sites(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            for entry in self.cases['entries']:
                for style in ['inline','shared']:
                    with self.subTest(entry=entry,style=style):
                        core,mapping=self.emit(checked,entry,style)
                        self.assertTrue(mapping)
                        self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
                        self.assertIn(':Row',core);self.assertIn(':slice.Row',core)
                        self.assertRegex(core,r'(?m)^\s*get\s+')
                        self.assertEqual(core.count('Store.rows'),1 if entry!='pair' else 2)
                        if entry=='pair':
                            self.assertEqual(core.count('Store.mirrors'),1)
                            self.assertEqual(core.count('Store.child'),1)

    def test_partial_initialization_does_not_fabricate_numeric_handle_initializers(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            for style in ['inline','shared']:
                core,_=self.emit(checked,'pair',style)
                destinations=re.findall(r'(?m)^\s*(?:field|get)\s+(\S+)\s+.*$',core)
                declarations=' '.join(re.findall(r'(?m)^\s*locals\s+(.+)$',core))
                types=dict(re.findall(r'(\S+):(\S+)',declarations))
                captures=[slot for slot in destinations if slot in types and types[slot]!='word']
                self.assertGreaterEqual(len(captures),5)
                self.assertIn('clear ',core)
                # Every continuation is checked separately by real Core, not by this text test.
                for slot in captures:
                    self.assertNotRegex(core,r'(?m)^\s*set\s+'+re.escape(slot)+r'\s+0\s*$')

    def test_frozen_scope_kind_copy_escape_and_two_index_refusals(self):
        for row in self.cases['refused']:
            data=self.two_index if row.get('provider') else self.interface
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:
                with self.checked(source_for(row),data):pass
            self.assertEqual(caught.exception.code,row['proposed_code'])

    def test_actual_schema_authority_is_required_before_partial_initialization(self):
        for missing in [True,False]:
            data=deepcopy(self.interface)
            row=next(n for n in data['nominals'] if n['name']==('Row' if missing else 'Store'))
            if missing:data['nominals'].remove(row)
            else:row['hostView']=1
            with self.subTest(missing=missing),self.assertRaises(Diagnostic) as caught:
                with self.checked((HERE/'candidate.vive').read_text(),data):pass
            self.assertEqual(caught.exception.code,'S_TYPE')

    def test_scalar_earlier_capture_index_and_trailing_string_slice_are_admitted(self):
        for row in self.cases['source_controls']:
            with self.subTest(case=row['id']),self.checked((HERE/row['source']).read_text()) as checked:
                self.assertIsInstance(json.dumps(context.describe(checked,'run',dependencies=True)),str)
                for style in ['inline','shared']:
                    core,mapping=self.emit(checked,'run',style)
                    self.assertTrue(mapping);self.assertIn('clear ',core)
                    if row['id'].startswith('P01'):self.assertEqual(core.count('Row.value'),1)

    def test_historical_indexed_initializer_adoption_preserves_old_invalid_body(self):
        old=json.loads((PARENT/'CASES.json').read_text())
        row=next(r for r in old['refused'] if r['id']=='N03-indexed-initializer')
        self.assertEqual(row['proposed_code'],'S_UNSUPPORTED')
        text=(PARENT/row['source']).read_text()
        for before,after in row['replace_once']:text=text.replace(before,after,1)
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(text):pass
        self.assertEqual(caught.exception.code,'S_TYPE')
        # Old entire recipe also indexes its now-Row as a slice. Isolate the promoted
        # initializer with its actual Row body, without changing original CASES.
        start=text.index('pub run(');end=text.index('pub pair(')
        promoted=text[:start]+'''pub run(view store:host Store,n:Wide)->Wide {
    view items := store.rows[0];
    return Wide(Item(items.value));
}

'''+text[end:]
        with self.checked(promoted) as checked:
            for style in ['inline','shared']:self.assertIn('get ',self.emit(checked,'run',style)[0])

    def test_word_only_native_transport_cannot_export_the_host_root(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            with self.assertRaises(Diagnostic) as caught:Emitter(checked).program('run',[])
            self.assertEqual(caught.exception.code,'S_VIEW')


if __name__=='__main__':unittest.main()
