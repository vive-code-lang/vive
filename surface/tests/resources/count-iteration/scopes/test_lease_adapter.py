"""Pure raw-gate controls; handcrafted records are not execution evidence."""
from collections import Counter
from copy import deepcopy
import importlib.util
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('_Lease_raw_draft',HERE/'qualify_lease_adapter.py')
m=importlib.util.module_from_spec(spec);sys.modules[spec.name]=m;spec.loader.exec_module(m)
latch=m.load(m.ROOT/m.LATCH,'_Lease_raw_pure_latch')
positive=m.load(m.ROOT/m.POSITIVE,'_Lease_raw_pure_retirement')
adapter=m.load(m.ROOT/m.HERE/'adapters.py','_Lease_raw_pure_adapter')
rt=positive.rt


class Preflight(unittest.TestCase):
    def setUp(self):
        no_process=patch('subprocess.Popen',side_effect=AssertionError('pure preflight cannot launch actors'))
        no_process.start();self.addCleanup(no_process.stop)
        self.reader=(m.ROOT/m.OLD/'preserved/provider.vive').read_text()
        self.lease=(m.ROOT/m.LEASE).read_text()
        self.cases=rt.decode((m.ROOT/m.HERE/'adapter-cases.json').read_text())['cases']

    def test_exact_four_declaration_alpha_and_eight_commutations(self):
        renamed,changes=m.rename_provider(self.reader)
        self.assertEqual(renamed,self.lease);self.assertEqual(len(changes),4)
        for profile in ('legacy',m.PROFILE):
            for case in self.cases:
                transform=(lambda text,controls:adapter._legacy.transform_provider(text,controls,family='vloop')) \
                    if profile=='legacy' else adapter.transform_provider
                a=transform(self.reader,case['provider']);b=transform(self.lease,case['provider'])
                self.assertEqual(m.rename_provider(a)[0],b)
                positive.raw_leaf_projection(self.reader,a,adapter._legacy)
                positive.raw_leaf_projection(self.lease,b,adapter._legacy)
                with self.assertRaises(ValueError):
                    positive.raw_leaf_projection(self.lease,b+'# changed non-leaf bytes\n',adapter._legacy)
        with self.assertRaises(ValueError):m.rename_provider(self.reader+self.reader)

    def test_exact_bounded_plan_with_frozen_fault_expectations(self):
        out=HERE/'never-created-plan';mapping=rt.decode((m.ROOT/m.HERE/'adapter-fault-mapping.json').read_text())
        scripted=[]
        for profile in ('legacy',m.PROFILE):
            for case in self.cases:
                label=profile+'-'+case['id'];path=out/(label+'.vive')
                item=dict(profile=profile,case=case,label=label,path=path)
                if case['id']=='close-success1':
                    item['fault']=deepcopy(mapping['expected_Reference_template'])
                    item['fault']['fault']=item['fault']['fault'].replace('<scripted_source>',str(path))
                scripted.append(item)
        r=SimpleNamespace(out=out,provider=out/'lease-original.vive',cases=self.cases,scripted=scripted,
            tools=dict(cc='/never/cc',lake='/never/lake'))
        plan=m.plan(r,latch)
        self.assertEqual(Counter(s['kind'] for s in plan),dict(version=2,admit=10,snapshot=10,
            **{'profile-refusal':7,'build':6,'native':24,'Reference':8,'fault':2}))
        self.assertEqual(len(plan),69);self.assertEqual(sum(bool(s.get('retire')) for s in plan),6)
        self.assertEqual(len({s['label'] for s in plan}),69)
        self.assertTrue(all(s['expected']['fault'].startswith(str(out)) for s in plan if s['kind']=='fault'))
        self.assertFalse(out.exists())

    def test_custom_launch_preserves_declared_lean_directory(self):
        receiver=m.receiver_class(latch,positive)
        for kind,declared in [('fault',m.ROOT/'core'),('profile-refusal',None)]:
            calls=[]
            def fake_run(argv,**kwargs):
                calls.append((argv,kwargs))
                return SimpleNamespace(returncode=0 if kind=='fault' else 1,
                    stdout='{}' if kind=='fault' else '',
                    stderr='' if kind=='fault' else
                    'cost-close-payload-v1 requires only VIVE_OBSERVER_REPORT')
            r=object.__new__(receiver)
            r.data=dict(commands=[],macro_refusals=[])
            r.tools=dict(python='UNIT_PYTHON');r.h=dict(processes=SimpleNamespace(run_process=fake_run))
            r.guard=lambda phase:None;r.save=lambda:None;r.norm=str
            offered=dict(kind=kind,label='UNIT',argv=['UNIT_TOOL'])
            if declared is not None:offered.update(cwd=str(declared),expected={'fault':'UNIT'})
            r.run(offered)
            expected=declared or m.ROOT
            self.assertEqual(len(calls),1)
            self.assertEqual(calls[0][1]['cwd'],expected)
            self.assertEqual(r.data['commands'][0]['cwd'],str(expected))


if __name__=='__main__':unittest.main()
