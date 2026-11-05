"""Frozen catalog Source controls with synthetic metadata; no native qualification."""
from copy import deepcopy
import hashlib
from importlib import import_module
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.model import Diagnostic, HostType
from surface.compiler.modules import load
from surface.compiler.parser import Parser
from surface.compiler.profiles import DEFAULT_SOURCE_PROFILE
from surface.tools.context import describe

baseline = import_module('surface.tests.component.test_ablation_main_receiver')
ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/projection-catalog'
CASES = json.loads((HERE/'cases.json').read_text())
REFUSALS = json.loads((HERE/'rejections.json').read_text())
PROGRAM = (HERE/'program.vive').read_text()


def prepare(files, *, interface=None, options=None, missing=False):
    directory = tempfile.TemporaryDirectory()
    root = Path(directory.name)
    for name,text in files.items():
        path=root/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_text(text)
    library=None if missing else CoreLibrary.for_source(ROOT/'surface/tests/host-ordering/algorithm/provider.vive',
        deepcopy(baseline.interface() if interface is None else interface), root)
    for key,value in (options or {}).items(): setattr(library,key,value)
    try: return directory,load(root/'source.vive',library)
    except BaseException: directory.cleanup();raise


class ProjectionCatalogSource(unittest.TestCase):
    def test_frozen_api_and_exact_prototype_control_match(self):
        edit=CASES['control_transformation'];control=PROGRAM.replace(edit['before'],edit['after'],1)
        expected={k:deepcopy(CASES['public_contract'][k]) for k in ('module','profile','domains','sums','functions')}
        expected['hosts']=deepcopy(baseline.FROZEN['source_plan']['host_schema'])
        expected['fingerprint']=hashlib.sha256(json.dumps(expected,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        for source in (PROGRAM,control):
            temporary,checked=prepare({'source.vive':source})
            try:
                self.assertEqual(checked.api(),expected)
                self.assertEqual(checked.api('run'),expected)
                for row in CASES['generated_private_signatures']:
                    fn=checked.functions[row['name']]
                    self.assertFalse(fn.public);self.assertIsNone(fn.body);self.assertIsNone(fn.core_target)
                    self.assertEqual(str(fn.result),row['result'])
                    self.assertEqual([[t.text,ty.root().name.api(),fn.modes[t.text]]
                        for (t,_),ty in zip(fn.params,fn.parameter_types)],row['parameters'])
            finally: temporary.cleanup()

    def test_frozen_source_refusals_and_admissions(self):
        for row in REFUSALS['source_cases']:
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:
                prepare(row['files'],missing=row['id']=='missing-provider')
            self.assertEqual(caught.exception.code,row['expected']['code'],row['id'])
        for row in CASES['admission_controls']:
            with self.subTest(case=row['id']):
                temporary,_=prepare(row['files']);temporary.cleanup()

    def test_legacy_core_spellings_remain_parseable(self):
        for row in CASES['parser_controls']:
            with self.subTest(case=row['id']):
                parser=Parser(row['source']);_,domains,functions=parser.parse()
                if row['id']=='legacy-equals-core-target':
                    self.assertEqual(functions['legacy'].core_target.token.text,'core')
                else:self.assertIn('core',domains)
                self.assertEqual(parser.core_projection_groups,[])

    def test_synthetic_metadata_refusals(self):
        for row in REFUSALS['metadata_controls']:
            interface=deepcopy(baseline.interface());selected=row['select'];options={}
            obj=interface
            if 'procedure' in selected:
                obj=next(p for p in interface['procedures'] if p['name']==selected['procedure'])
                procedure=obj
                if 'formal' in selected:obj=next(f for f in obj['formals'] if f['name']==selected['formal'])
            elif 'nominal' in selected:obj=next(n for n in interface['nominals'] if n['name']==selected['nominal'])
            for change in row['changes']:
                operation=change.get('operation')
                if change.get('object')=='CoreLibrary':options[change['field']]=change['value']
                elif operation=='duplicate selected procedure':interface['procedures'].append(deepcopy(procedure))
                elif operation=='insert formal before result':procedure['formals'].insert(-1,deepcopy(change['formal']))
                elif operation=='delete selected nominal':interface['nominals'].remove(obj)
                elif operation=='delete':del obj[change['field']]
                else:obj[change['field']]=deepcopy(change['value'])
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:
                prepare(row['files'],interface=interface,options=options)
            self.assertEqual(caught.exception.code,row['expected']['code'],row['id'])

    def test_context_identifies_group_without_an_editable_body(self):
        temporary,checked=prepare({'source.vive':PROGRAM})
        try:
            data=describe(checked,'run')
            for name in ('host_order_count','host_index_count'):
                fn=data['functions'][name]
                self.assertEqual(fn['body'],'Core binding')
                self.assertEqual(fn['binding_origin']['kind'],'core-projection-group')
                self.assertEqual(fn['binding_origin']['member'],name)
                self.assertEqual(fn['binding_origin']['start']['line'],7)
        finally:temporary.cleanup()


if __name__=='__main__':unittest.main()
