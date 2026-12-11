"""Frozen nested-path Source controls using supplied provider declarations."""
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import Diagnostic, Provider, bind_inputs, export, load
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/host-fields/paths'


def source_for(row):
    value=(HERE/row['source']).read_text()
    for old,new in row.get('replace_once',[]):
        if value.count(old)!=1:
            raise ValueError('literal Source replacement must match once')
        value=value.replace(old,new)
    return value+row.get('append','')


class HostPaths(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=json.loads((HERE/'CASES.json').read_text())
        cls.interface=json.loads((HERE/'provider-interface.json').read_text())
        cls.recursive=json.loads((HERE/'recursive-provider-interface.json').read_text())

    def setUp(self):
        guard=patch('surface.tools.core_interface.read_projection',side_effect=AssertionError('Source control queried a provider'))
        guard.start();self.addCleanup(guard.stop)

    @contextmanager
    def checked(self,text,metadata=None,recursive=False):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'source.vive').write_text(text)
            provider=HERE/('recursive-provider.vive' if recursive else 'provider.vive')
            data=deepcopy(metadata if metadata is not None else self.recursive if recursive else self.interface)
            library=Provider.for_source(provider,data,root)
            yield load(root/'source.vive',library,source_profile='readonly-bytes')

    def test_manual_and_reused_histories_remain_distinct(self):
        self.assertEqual(len(self.cases['behaviors']),18)
        self.assertEqual([r['expected']['value'] for r in self.cases['behaviors'][-4:]],[17,15,None,18])
        self.assertEqual([r['expected']['value'] for r in self.cases['native_only_effect_controls']],[10,None])
        self.assertEqual(len(self.cases['refused']),10)
        self.assertEqual([n['name'] for n in self.interface['nominals']],['Root','Child','Twin','Envelope'])
        self.assertTrue(all(n['hostView'] is True for n in self.interface['nominals']))

    def test_public_api_and_context_keep_complete_nominal_closure(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            for entry,root in [('run','Root'),('repeated','Root'),('two','Root'),('deep','Envelope')]:
                with self.subTest(entry=entry):
                    api=checked.api(entry)
                    expected=self.cases['host_schema'] if root=='Envelope' else self.cases['host_schema'][:3]
                    self.assertEqual(api['hosts'],expected)
                    self.assertEqual(api['domains'],{'Wide':[0,63]})
                    self.assertEqual(api['functions'][entry]['parameters'],[['outer' if root=='Envelope' else 'row',{'host':root}],['gate','Bool']])
                    view=context.describe(checked,entry,dependencies=True)
                    self.assertEqual(view['hosts'],expected)
                    self.assertEqual(view['domains'],self.cases['domains'])
                    self.assertIsInstance(json.dumps(view),str)

    def test_both_emitters_keep_typed_children_and_read_site_maps(self):
        for source in ['candidate.vive','accessor.vive']:
            with self.checked((HERE/source).read_text()) as checked:
                for entry in self.cases['entries']:
                    for style in ['inline','shared']:
                        with self.subTest(source=source,entry=entry,style=style):
                            core,mapping=export(checked, entry, calls=style)
                            self.assertTrue(mapping)
                            self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
                            if source=='candidate.vive':
                                self.assertIn('Root.primary',core)
                                self.assertIn('Child.value',core)
                                self.assertIn(':Child',core)
                                self.assertIn('clear ',core)
                                if entry=='two':
                                    self.assertIn('Root.mirror',core);self.assertIn(':Twin',core)
                                if entry=='deep':
                                    self.assertIn('Envelope.root',core);self.assertIn(':Root',core)

    def test_checked_path_domains_and_remaining_refusals(self):
        for row in self.cases['refused']:
            code={'N07-store-child':'S_UNSUPPORTED','N09-return-child':'S_TYPE'}.get(row['id'],row['proposed_code'])
            with self.subTest(case=row['id']):
                domain = {'N01-bare-word': 'Wide', 'N02-not-immediate': 'Count'}.get(row['id'])
                if domain:
                    source = source_for(row)
                    control = source.replace('row.primary.value', f'{domain}(row.primary.value)', 1)
                    with self.checked(source) as direct, self.checked(control) as explicit:
                        self.assertEqual(export(direct, 'run')[0], export(explicit, 'run')[0])
                    continue
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked(source_for(row)):pass
                self.assertEqual(caught.exception.code,code)

    def test_transitive_missing_and_malformed_authority_reject_before_reads(self):
        for identity in ['A01','A02']:
            data=deepcopy(self.interface);child=next(n for n in data['nominals'] if n['name']=='Child')
            if identity=='A01':data['nominals'].remove(child)
            else:child['hostView']=1
            with self.subTest(case=identity):
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked((HERE/'candidate.vive').read_text(),data):pass
                self.assertEqual(caught.exception.code,'S_TYPE')
        data=deepcopy(self.recursive)
        data['nominals'][0]['fields'][0]['ty']['name']='Missing'
        with self.assertRaises(Diagnostic) as caught:
            with self.checked((HERE/'cycle.vive').read_text(),data,recursive=True):pass
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_finite_recursive_schema_paths_admit_without_layout_expansion(self):
        for source in ['cycle.vive','deeper.vive']:
            with self.subTest(source=source),self.checked((HERE/source).read_text(),recursive=True) as checked:
                self.assertEqual([n['name'] for n in checked.api('run')['hosts']],['Loop'])
                for style in ['inline','shared']:
                    core,_=export(checked, 'run', calls=style)
                    self.assertIn('Loop.next',core)
        # No cyclic Reference input or native object is executed by this test.

    def test_long_finite_path_through_recursive_schema(self):
        with self.checked((HERE/'depth-limit.vive').read_text(),recursive=True) as checked:
            core, _ = export(checked, 'run')
            self.assertIn('Loop.next', core)

    def test_standalone_word_export_does_not_grant_host_transport(self):
        with self.checked((HERE/'candidate.vive').read_text()) as checked:
            with self.assertRaises(Diagnostic) as caught:bind_inputs(checked, 'run',[])
            self.assertEqual(caught.exception.code,'S_VIEW')


if __name__=='__main__':unittest.main()
