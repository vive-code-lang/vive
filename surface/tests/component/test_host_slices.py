"""Frozen host-slice Source controls; provider capture is not fresh authority."""
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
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
HERE=ROOT/'surface/tests/host-fields/slices'


def source_for(row):
    text=(HERE/row['source']).read_text()
    for old,new in row.get('replace_once',[]):
        if text.count(old)!=1:raise ValueError('literal Source replacement must match once')
        text=text.replace(old,new)
    return text+row.get('append','')


class HostSlices(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=json.loads((HERE/'CASES.json').read_text())
        cls.interface=json.loads((HERE/'provider-interface.json').read_text())

    def setUp(self):
        for name in ('Popen','run','check_output'):
            guard=patch.object(subprocess,name,side_effect=AssertionError('Source-only control launched process'))
            guard.start();self.addCleanup(guard.stop)
        guard=patch('surface.compiler.core_interface.read_projection',side_effect=AssertionError('Source-only control queried provider'))
        guard.start();self.addCleanup(guard.stop)

    @contextmanager
    def checked(self,text,metadata=None):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'source.vive').write_text(text)
            library=CoreLibrary.for_source(HERE/'provider.vive',deepcopy(self.interface if metadata is None else metadata),root)
            yield load(root/'source.vive',library,source_profile=SourceProfile.READONLY_BYTES)

    def test_independent_values_and_effects_stay_separate(self):
        self.assertEqual([r['expected']['value'] for r in self.cases['behaviors']],
                         [5,2,None,None,0,None,0,2,None,2,None,None,18,5])
        self.assertEqual([r['expected']['value'] for r in self.cases['native_only_effect_controls']],[10,None])
        self.assertEqual(len(self.cases['refused']),10)
        self.assertEqual(len(self.cases['authority_controls']),3)
        self.assertEqual(len(self.interface['nominals']),9)
        self.assertTrue(all(r['hostView'] is True for r in self.interface['nominals']))

    def test_selected_public_contracts_and_context_keep_exact_host_closure(self):
        for source in ['candidate.vive','accessor.vive']:
            with self.subTest(source=source),self.checked((HERE/source).read_text()) as checked:
                for entry,shape in self.cases['entries'].items():
                    with self.subTest(entry=entry):
                        api=checked.api(entry)
                        self.assertEqual(api['domains'],{'Wide':[0,63]})
                        self.assertEqual(api['functions'][entry]['parameters'],[[shape['parameter'],{'host':shape['root']}],['n','Wide']])
                        expected=['Order','Condition'] if shape['root']=='Order' else ['Store','Row','Twin']
                        self.assertEqual([r['name'] for r in api['hosts']],expected)
                        view=context.describe(checked,entry,dependencies=True)
                        self.assertEqual([r['name'] for r in view['hosts']],expected)
                        self.assertIsInstance(json.dumps(view),str)

    def test_both_emitters_preserve_checked_scalar_and_slice_operation_maps(self):
        for source in ['candidate.vive','accessor.vive']:
            with self.checked((HERE/source).read_text()) as checked:
                for entry in self.cases['entries']:
                    for style in ['inline','shared']:
                        with self.subTest(source=source,entry=entry,style=style):
                            core,mapping=Emitter(checked).program_export(entry) if style=='inline' else emit_shared(checked,entry)
                            self.assertTrue(mapping)
                            self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
                            if source=='candidate.vive':
                                self.assertIn(':slice.',core)
                                self.assertIn('clear ',core)
                                if entry!='count':self.assertIn('get ',core)
                                if entry in ['run','count']:self.assertIn('len ',core)

    def test_literal_and_loop_controls_are_source_only_positives(self):
        for row in self.cases['source_controls']:
            source=row['source']
            if row['id']=='L03-loop-reentry':
                # Frozen proposal used reserved local sum; preserve its old-parser refusal.
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked((HERE/source).read_text()):pass
                self.assertEqual(caught.exception.code,'S_SYNTAX')
                source='loop-total.vive'  # Separately informed local-spelling adoption.
            with self.subTest(case=row['id']),self.checked((HERE/source).read_text()) as checked:
                for style in ['inline','shared']:
                    core,_=Emitter(checked).program_export('run') if style=='inline' else emit_shared(checked,'run')
                    self.assertIn('get ',core)
                    if row['id']=='L02-max-u64':self.assertIn('18446744073709551615',core)
        # No target, maximum-index or loop-runtime claim follows.

    def test_frozen_refusals_keep_preimplementation_diagnostic_codes(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:
                with self.checked(source_for(row)):pass
            self.assertEqual(caught.exception.code,row['proposed_code'])

    def test_missing_or_malformed_transitive_authority_cannot_enable_paths(self):
        for row in self.cases['authority_controls']:
            data=deepcopy(self.interface)
            target='Group' if row['id'].startswith('A03') else 'Row'
            nominal=next(r for r in data['nominals'] if r['name']==target)
            if row['id'].startswith('A02'):nominal['hostView']=1
            else:data['nominals'].remove(nominal)
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:
                with self.checked((HERE/row['source']).read_text(),data):pass
            self.assertEqual(caught.exception.code,row['proposed_code'])

    def test_len_on_a_record_is_schema_lookup_not_implicit_slice_length(self):
        text='module record_len; pub domain N = 0..63; pub run(view row:host Row)->N { return N(row.len); }'
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(text):pass
        self.assertEqual(caught.exception.code,'S_TYPE')
        data=deepcopy(self.interface)
        row=next(r for r in data['nominals'] if r['name']=='Row')
        row['fields'][0]['name']='len'
        with self.checked(text,data) as checked:
            core,_=Emitter(checked).program_export('run')
            self.assertIn('Row.len',core)
            self.assertNotIn('\n  len ',core)
        # Altered metadata is a synthetic Source control, not fresh Core/native authority.

    def test_standalone_word_transport_does_not_admit_host_inputs(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            with self.assertRaises(Diagnostic) as caught:Emitter(checked).program('run',[])
            self.assertEqual(caught.exception.code,'S_VIEW')


if __name__=='__main__':unittest.main()
