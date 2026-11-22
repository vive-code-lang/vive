"""Frozen host-text controls using supplied provider declarations."""
from contextlib import contextmanager
from copy import deepcopy
import json
import re
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import Diagnostic, Provider, bind_inputs, export, load, request
from surface.tools import context

ROOT=Path(__file__).resolve().parents[3]
HERE=ROOT/'surface/tests/host-fields/text'


def source_for(row):
    value=(HERE/row['source']).read_text()
    for old,new in row.get('replace_once',[]):
        if value.count(old)!=1:raise ValueError('literal replacement must match once')
        value=value.replace(old,new)
    return value+row.get('append','')


class HostText(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=json.loads((HERE/'CASES.json').read_text())
        cls.interface=json.loads((HERE/'provider-interface.json').read_text())

    def setUp(self):
        guard=patch('surface.tools.core_interface.read_projection',side_effect=AssertionError('Source-only test queried provider'))
        guard.start();self.addCleanup(guard.stop)

    @contextmanager
    def checked(self,text,metadata=None):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'source.vive').write_text(text)
            library=Provider.for_source(HERE/'provider.vive',deepcopy(self.interface if metadata is None else metadata),root)
            yield load(root/'source.vive',library,source_profile='readonly-bytes')

    def test_frozen_values_keep_false_distinct_from_trap(self):
        self.assertEqual([r['expected']['value'] for r in self.cases['behaviors']],
                         [1,1,0,1,0,0,1,None,None,None,0,1,0,1])
        self.assertEqual(len(self.cases['native_only_effect_controls']),2)
        self.assertEqual(len(self.cases['refused']),10)
        self.assertEqual(len(self.cases['authority_controls']),3)
        regions=[r['expected_reference']['byte_regions'] for r in self.cases['behaviors']]
        self.assertTrue(any([97,0,98] in row for row in regions))
        self.assertTrue(any([195,169] in row and [101,204,129] in row for row in regions))

    def test_public_bool_api_and_context_keep_both_complete_host_roots(self):
        for source in ['candidate.vive','accessor.vive']:
            with self.subTest(source=source),self.checked((HERE/source).read_text()) as checked:
                for entry in ['run','different','same']:
                    api=checked.api(entry)
                    self.assertEqual(api['domains'],{'Wide':[0,63]})
                    self.assertEqual(api['functions'][entry]['result'],'Bool')
                    self.assertEqual(api['functions'][entry]['parameters'],[
                        ['order',{'host':'Order'}],['index',{'host':'Index'}],['i','Wide'],['j','Wide']])
                    self.assertEqual([r['name'] for r in api['hosts']],['Order','Condition','Index','IndexField'])
                    view=context.describe(checked,entry,dependencies=True)
                    self.assertEqual([r['name'] for r in view['hosts']],['Order','Condition','Index','IndexField'])
                    self.assertIsInstance(json.dumps(view),str)

    def test_both_emitters_keep_text_comparison_and_source_maps(self):
        for source in ['candidate.vive','accessor.vive']:
            with self.checked((HERE/source).read_text()) as checked:
                for entry in ['run','different','same']:
                    for style in ['inline','shared']:
                        with self.subTest(source=source,entry=entry,style=style):
                            core,mapping=export(checked, entry, calls=style)
                            self.assertTrue(mapping)
                            self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
                            if source=='candidate.vive':
                                self.assertIn('str-eq ',core)
                                self.assertIn(':str',core)
                                self.assertIn('clear ',core)

    def test_index_calls_are_registered_once_per_authored_occurrence(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            functions = request('inspect', **checked.fields, observations=True)['functions']
            source = (HERE / 'candidate.vive').read_text().splitlines()
            sites = [
                (expr['line'], expr['column'])
                for entry in ('run', 'different', 'same')
                for expr in functions[entry]['expressions']
                if expr['type'] == 'Pos' and
                source[expr['line'] - 1][expr['column'] - 1:].startswith('position(')
            ]
            expected = [(line, match.start() + 1)
                        for line, body in enumerate(source, 1) if 'return ' in body and '[' in body
                        for match in re.finditer(r'\bposition\(', body)]
            self.assertEqual(len(expected), 6)
            self.assertCountEqual(sites, expected)

    def test_each_host_path_step_requires_its_schema_and_kind(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']):
                if row['id'] == 'N06-two-host-indices':
                    with self.checked(source_for(row)) as checked:
                        export(checked, 'run', calls='shared')
                    continue
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked(source_for(row)):pass
                self.assertEqual(caught.exception.code,row['proposed_code'])

    def test_complete_exact_public_schema_is_required(self):
        for row in self.cases['authority_controls']:
            data=deepcopy(self.interface)
            # CASES discloses exact authority mutations; no structural shape grant.
            identity=row['id']
            target='Condition' if identity.startswith('A02') else 'IndexField'
            nominal=next(n for n in data['nominals'] if n['name']==target)
            if identity.startswith('A02'):nominal['hostView']=1
            elif identity.startswith('A03'):
                member=next(f for f in nominal['fields'] if f['name']=='name')
                member['ty']={'kind':'word'}
            else:data['nominals'].remove(nominal)
            with self.subTest(case=identity):
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked((HERE/row['source']).read_text(),data):pass
                self.assertEqual(caught.exception.code,row['proposed_code'])

    def test_ordinary_scalar_and_bool_comparisons_keep_their_existing_types(self):
        text=(HERE/'candidate.vive').read_text()+'\npub scalar(n:Wide)->Bool { return (n == 0) || (true != false); }\n'
        with self.checked(text) as checked:
            self.assertEqual(checked.api('scalar')['functions']['scalar']['result'],'Bool')
            core,_=export(checked, 'scalar')
            self.assertNotIn('str-eq ',core)
        text=(HERE/'candidate.vive').read_text()+'\nbad(n:Wide)->Bool { return n == true; }\n'
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(text):pass
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_standalone_word_transport_does_not_grant_host_inputs(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            with self.assertRaises(Diagnostic) as caught:bind_inputs(checked, 'run',[])
            self.assertEqual(caught.exception.code,'S_VIEW')


if __name__=='__main__':unittest.main()
