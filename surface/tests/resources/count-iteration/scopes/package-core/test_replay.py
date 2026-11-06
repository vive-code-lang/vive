"""Pure selected9 preflight controls. No language targets or compiler imports."""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=next(p for p in HERE.parents if (p/'surface/vive').is_file())
PACKET=ROOT/'surface/tests/resources/count-iteration/scopes'


def load(path,name):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module;spec.loader.exec_module(module)
    return module


s=load(HERE/'selection.py','_selected9_pure_plan')
c=load(PACKET/'runtime_codecs.py','_selected9_pure_codecs')
a=load(PACKET/'admission.py','_selected9_pure_declarations')


def rows():
    return c.rows(json.loads((PACKET/'matrix.json').read_text()),json.loads((PACKET/'additions/matrix.json').read_text()))


def offered():
    values=s.selected_rows(rows());out=ROOT/'.local/never-created-selected9-pure-plan'
    scripts={};sources=[];units=[]
    for row in values:
        key=row['provider_kind']+':'+c.canonical(row['provider'])
        if key not in scripts:
            ident='script-'+str(len(scripts)).zfill(2)
            scripts[key]=dict(id=ident,kind=row['provider_kind'],path=out/'scripted'/ident/'provider.vive')
    for policy in ('keep','replace'):
        for template,entries in a.MODULES.items():
            chosen=[entry for entry in entries if any(r['template']==template and r['entry']==entry for r in values)]
            if not chosen:continue
            ident=template.removesuffix('.vive.in').replace('/','-')+'-'+policy
            source=dict(id=ident,path=out/'sources'/(ident+'.vive'),provider='lease' if template=='lease.vive.in' else 'reader')
            sources.append(source)
            api=a.public_api(a.expand((PACKET/template).read_text(),policy),entries)
            for entry in chosen:
                selected=[r for r in values if r['template']==template and r['entry']==entry]
                for style in ('inline','shared'):
                    name=ident+'-'+entry+'-'+style;directory=out/'units'/name;groups=[]
                    for key,script in scripts.items():
                        part=[r for r in selected if r['provider_kind']+':'+c.canonical(r['provider'])==key]
                        if part:groups.append(dict(script=script,rows=part,path=out/'reference'/name/script['id']/'client.vive'))
                    units.append(dict(id=name,directory=directory,core=directory/'generated.vive',source=source,entry=entry,
                        style=style,arity=len(api['functions'][entry]['parameters']),rows=selected,groups=groups))
    r=SimpleNamespace(root=ROOT,out=out,sources=sources,scripts=scripts,units=units,codec=c,
        providers={kind:out/'providers'/(kind+'.vive') for kind in ('reader','lease')},
        tools=dict(python='/never/python',lake='/never/lake',cc='/never/cc'),transport=out/'result.c',observer=out/'observer.c')
    latch=SimpleNamespace(REFERENCE='surface/tests/results/Reference.lean',MODES=dict(O0=['-O0'],O2=['-O2'],
        sanitized=['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']))
    return r,latch


class SelectedCompatibility(unittest.TestCase):
    def setUp(self):
        guard=patch('subprocess.Popen',side_effect=AssertionError('pure preflight launched a process'))
        guard.start();self.addCleanup(guard.stop)

    def test_selected_inventory_and_roles(self):
        selected=s.selected_rows(rows())
        self.assertEqual([r['id'] for r in selected],s.SELECTED)
        self.assertEqual([r['id'].split('-')[0] for r in selected],['R06','R08','R11','R12','R14','R31','L02','A02','A04'])
        self.assertEqual(s.COVERAGE['selected_histories'],9)
        with self.assertRaises(ValueError):s.selected_rows(rows()[:-1])
        altered=rows();altered[5]['id']='wrong-R06'
        with self.assertRaises(ValueError):s.selected_rows(altered)

    def test_small_plan_widths_modes_grants_and_retirement(self):
        r,latch=offered();plan=s.plan(r,latch)
        self.assertEqual(len(plan),434);self.assertEqual(len(r.units),20)
        self.assertEqual(sum(len(u['rows']) for u in r.units),36)
        self.assertEqual(sorted({u['arity'] for u in r.units}),[1,2,3])
        self.assertEqual(sum(spec['kind']=='native' for spec in plan),108)
        self.assertEqual({spec['mode'] for spec in plan if spec['kind']=='native'},{'O0','O2','sanitized'})
        for unit in r.units:
            part=[spec for spec in plan if spec.get('unit')==unit['id']]
            denied=[spec for spec in part if spec['kind']=='grant-denial']
            self.assertEqual([d['category'] for d in denied],['missing','Surface-path','generated-Core'])
            self.assertNotIn('--trust-foreign-module',denied[0]['argv'])
            self.assertEqual(denied[1]['argv'][-1],str(unit['source']['path']))
            self.assertEqual(denied[2]['argv'][-1],str(unit['core']))
            valid=next(spec for spec in part if spec['kind']=='export')
            self.assertEqual(valid['argv'][-1],str(r.providers[unit['source']['provider']]))
            self.assertEqual(sum(spec['kind']=='native' and spec['retire'] for spec in part),3)
        r.units.pop()
        with self.assertRaises(ValueError):s.plan(r,latch)

    def test_completed_new_build_and_exact_tree(self):
        data=dict(status='built-current-integrated-Core',source_revision=s.CORE_BUILD,
            actual_core_tools_built_from=s.CORE_BUILD,core_tree=s.CORE_TREE,targets=s.TARGETS,failures=[],
            commands=[dict(target=name,argv=['lake','build',name],outcome='completed',returncode=0) for name in s.TARGETS])
        s.build_provenance(data)
        for change in (lambda d:d.update(status='running'),lambda d:d['commands'].pop(),
                       lambda d:d.update(core_tree='0'*40),lambda d:d.update(actual_core_tools_built_from=a.CORE_BUILD),
                       lambda d:d['commands'][0].update(returncode=True)):
            bad=deepcopy(data);change(bad)
            with self.assertRaises(ValueError):s.build_provenance(bad)
        with self.assertRaises(ValueError):s.build_provenance({})

    def test_style_specific_val_and_exact_two_result_abi(self):
        for width in (1,2,3):
            for style in ('inline','shared'):
                fields=[dict(ty={'kind':'word'},entry=True,ok=True,err=True,
                    **({'valueInput':True} if style=='inline' else {})) for _ in range(width)]
                fields += [dict(ty={'kind':'word'},entry=False,ok=True,err=False) for _ in range(2)]
                interface=dict(procedures=[dict(name='surface_export',params=[],keyParams=[],orderParams=[],formals=fields)])
                c.check_core_abi(interface,width);s.callable_metadata(interface,width,style)
                bad=deepcopy(interface)
                if style=='inline':bad['procedures'][0]['formals'][0].pop('valueInput')
                else:bad['procedures'][0]['formals'][0]['valueInput']=True
                with self.assertRaises(ValueError):s.callable_metadata(bad,width,style)
                bad=deepcopy(interface);bad['procedures'][0]['formals'][-1]['valueInput']=True
                with self.assertRaises(ValueError):s.callable_metadata(bad,width,style)
                bad=deepcopy(interface);bad['procedures'][0]['formals'][-1]['err']=True
                with self.assertRaises(ValueError):c.check_core_abi(bad,width)
                signature=', '.join([*['uint64_t a'+str(i) for i in range(width)],'uint64_t *tag','uint64_t *payload'])
                c.check_c_abi('bool vive_r2_entry('+signature+') { return true; }',width)
                with self.assertRaises(ValueError):c.check_c_abi('bool vive_r2_entry('+signature+', uint64_t *third) { return true; }',width)

    def test_policy_error_zero_and_physical_falsewrite_controls(self):
        selected={r['id'].split('-')[0]:r for r in s.selected_rows(rows())}
        self.assertEqual(c.result_literal(selected['R06']['keep'])['words'],[1,0])
        self.assertEqual(c.result_literal(selected['R06']['replace'])['words'],[1,9])
        self.assertEqual(c.result_literal(selected['R08']['replace'])['words'],[1,0])
        with self.assertRaises(ValueError):c.check_native(c.native_literal(selected['R06'],'replace'),selected['R06'],'keep')
        raw=c.native_literal(selected['A02'],'keep')
        self.assertFalse(raw['ok']);self.assertEqual(raw['outputs_after'],[91,92,93])
        for change in (lambda v:v['outputs_after'].__setitem__(2,0),
            lambda v:v['physical'].update(logical_native_token=2),lambda v:v['events'].reverse(),
            lambda v:v['physical'].update(read_and_close_use_exact_opened_file=False)):
            bad=deepcopy(raw);change(bad)
            with self.assertRaises(ValueError):c.check_native(bad,selected['A02'],'keep')

    def test_lease_prefix_and_input_padding(self):
        lease=next(r for r in s.selected_rows(rows()) if r['provider_kind']=='lease')
        raw=c.native_literal(lease,'keep');view=c.check_native(raw,lease,'keep')
        self.assertEqual(view['events'],lease['events']);self.assertEqual(raw['physical'],view['physical'])
        with self.assertRaises(ValueError):c.lease_events(['unknown:ok'])
        for row in s.selected_rows(rows()):
            args=c.native_arguments(row)
            self.assertEqual(len(args),13)
            self.assertEqual(args[:len(row['inputs'])],row['inputs'])
            self.assertEqual(args[len(row['inputs']):3],[0]*(3-len(row['inputs'])))


if __name__=='__main__':unittest.main()
