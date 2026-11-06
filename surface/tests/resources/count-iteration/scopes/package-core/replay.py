#!/usr/bin/env python3
"""Selected9 ordinary Surface compatibility against the package-capable Core build.

Separate compatibility adapter. No changes to the published b985 receiver or pins.
"""
import argparse
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path
import stat
import sys

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=next(p for p in HERE.parents if (p/'surface/vive').is_file() and (p/'AGENTS.md').is_file())
PACKET='surface/tests/resources/count-iteration/scopes/'
ADIR='surface/authoring/count-resource/'
OLD='surface/tests/resources/count-iteration/'
ADAPTER='5d082c9142a4f1dfafbf8233c9741bfcb844e050'
TRANSPORT='d9cefe1b98b08d908433bfe20e99a087be62404a'
PASSED='passed-selected9-Surface-package-Core-compatibility'
FAILED='failed-selected9-Surface-package-Core-compatibility'


def require(value,message):
    if not value: raise ValueError(message)


def load(path,name):
    require(path.resolve()==path and not path.is_symlink(),'redirected helper')
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module;spec.loader.exec_module(module)
    require(Path(module.__file__).resolve()==path,'wrong helper origin')
    return module


selected=load(HERE/'selection.py','_package_selected9_plan')


def receiver_class(runtime,latch,positive,admission,codec,pre):
    Base=latch.receiver_class(positive);rt=positive.rt
    class Receiver(Base):
        def __init__(self,args,tools,processes):
            args.phase='selected9-package-Core-ordinary-Surface-compatibility';args.fixture_revision=admission.FREEZE
            super().__init__(args,tools,processes,None)
            self.root=ROOT;self.codec=codec;self.declared=[];self.sources=[];self.scripts={};self.interfaces={}
            self.data.update(format='selected9-package-Core-Surface-compatibility-1',status='running',
                actual_core_tools_built_from=selected.CORE_BUILD,projections=[],raw_leaf_projections=[],
                payload_products=[],grant_refusals=[],value_input_products=[],coverage=deepcopy(selected.COVERAGE),
                selected_ids=selected.SELECTED,
                helper_adaptations=[
                    'Reuse guarded latch recorder and positive.Qualifier.run/identity/retirement only; no old setup.',
                    'Reuse public R2 execute and pure codecs/prerequisite readers without changing their files or constants.',
                    'Separate setup validates new exact seven-target build/tree instead of the public b985 admission setup.',
                    'Separate plan preserves public argv but selects9 histories/20exports/434actors; no39/1358 runtime claim.',
                    'Add style-specific valueInput checks after actual client/projection snapshots.'],
                limits='Ordinary Source file/provider compatibility only, not Surface package publishing. '
                    'Selected original Reader6/Lease1 plus additive2; no new independent histories, '
                    'whole39 replay, native theorem, performance, costs, context/editor or mutation qualification.')
            self.data.pop('counts_executed',None)
            self.data['cost_counts_executed']=False
            self.save()

        def guard(self,phase):
            super().guard(phase)
            rt.same(self.git('status','--porcelain','--',PACKET),'','dirty R2 helper/fixture dependency')

        def fail(self,error,stage):
            super().fail(error,stage);self.data['status']=FAILED;self.save()

        def receipt(self,path,name):
            path=path.absolute();info=path.lstat()
            require(path.resolve()==path and stat.S_ISREG(info.st_mode) and info.st_uid==os.getuid(),'unsafe prerequisite')
            text=path.read_text()
            self.receipts[path]=(text,[info.st_dev,info.st_ino,info.st_size,info.st_mtime_ns,stat.S_IMODE(info.st_mode)])
            self.retain(self.out/'prerequisites'/name,text,role='separately-produced-prerequisite')
            return rt.decode(text)

        def setup(self):
            rt.same(self.args.core_tools_built_from,selected.CORE_BUILD,'wrong actual package-Core build')
            rt.same(self.args.core_source_review,selected.CORE_BUILD,'review must identify the exact merged Core build')
            for revision in (self.args.source_revision,selected.CORE_BUILD):
                rt.same(self.git('rev-parse',revision+':core').strip(),selected.CORE_TREE,'Core source differs from reviewed built tree')
            self.data['core_source_review']=dict(revision=selected.CORE_BUILD,core_tree=selected.CORE_TREE,
                incoming_package_review='4bbe67c9b3fc8ce5078574ce997d6e4218675ecc',
                incoming_tip='884d683c46468904ba7755fe6d34b9b318ae0955',
                basis='Reviewed package source plus identical full Core Git trees at producing Source and actual build; no old-tool relabel.')
            for name in ('replay.py','selection.py','test_replay.py','README.md'):
                path=HERE/name
                text=self.bind(self.args.source_revision,path.relative_to(ROOT).as_posix())
                self.retain(self.out/'adapter-source'/name,text,role='Git-bound-reviewed-compatibility-adapter')
            helpers=[PACKET+n for n in ('runtime.py','runtime_codecs.py','runtime_prerequisites.py','admission.py')]
            helpers += [runtime.LATCH,runtime.POSITIVE,latch.OLD,latch.PROCESS,latch.REFERENCE,
                runtime.LEASE_QUALIFIER,PACKET+'transport/check.py']
            for path in helpers:self.bind(self.args.source_revision,path)
            self.data['helper_inventory']=helpers
            for path in ('core','surface/compiler','surface/tools','surface/vive'):
                self.data['source_objects'][path]=self.git('rev-parse',self.args.source_revision+':'+path).strip()
            original=self.bind(admission.FREEZE,PACKET+'matrix.json')
            additions=self.bind(admission.ADDITIONS,PACKET+'additions/matrix.json')
            self.retain(self.out/'inputs/original34.json',original,role='unchanged-original34-literals')
            self.retain(self.out/'inputs/additive5.json',additions,role='unchanged-additive5-literals')
            self.rows=selected.selected_rows(codec.rows(rt.decode(original),rt.decode(additions)))
            reader=self.bind(admission.READER,admission.READER_PATH)
            lease=self.bind(admission.PROVIDERS,PACKET+'providers/lease.vive')
            self.providers={}
            for kind,text in [('reader',reader),('lease',lease)]:
                path=self.out/'providers'/(kind+'.vive');self.retain(path,text,role='actual-declaring-provider',provider=kind)
                self.providers[kind]=path
            selected.build_provenance(self.receipt(self.args.build_report,'actual-Core-build.json'))
            self.data['build_provenance_review']=dict(source=selected.CORE_BUILD,core_tree=selected.CORE_TREE,
                targets=selected.TARGETS,basis='Completed seven-target receipt; actual used tools guarded during this new replay.')
            for path in (ADIR+'adapters.py',OLD+'reference.py'):self.bind(ADAPTER,path)
            adapter=load(ROOT/ADIR/'adapters.py','_package_selected_raw_adapter')
            require(Path(adapter._legacy.__file__).resolve()==ROOT/OLD/'reference.py','wrong raw adapter helper')
            raw=self.receipt(self.args.reader_adapter_report,'Reader-raw-qualified.json')
            pre.reader(raw,positive,adapter,ROOT)
            for path,text in raw['inputs'].items():rt.same(text,self.bind(ADAPTER,path),'Reader raw input changed')
            cases=rt.decode(self.bind(ADAPTER,ADIR+'adapter-cases.json'))['cases']
            mapping=rt.decode(self.bind(ADAPTER,ADIR+'adapter-fault-mapping.json'))
            probe=self.bind(ADAPTER,ADIR+'adapter-probe.vive.inc')
            lease_module=load(ROOT/runtime.LEASE_QUALIFIER,'_package_selected_Lease_prerequisite')
            renamed,alpha=lease_module.rename_provider(reader);rt.same(renamed,lease,'Lease changed beyond qualified alpha rename')
            self.data['Lease_provider_alpha']=alpha
            pre.lease(self.receipt(self.args.lease_adapter_report,'Lease-raw-qualified.json'),lease_module,latch,
                adapter,positive,cases,mapping,probe,lease,ROOT)
            for name in ('result.c','driver.c','check.py'):self.bind(TRANSPORT,PACKET+'transport/'+name)
            transport_module=load(ROOT/PACKET/'transport/check.py','_package_selected_transport_prerequisite')
            pre.transport(self.receipt(self.args.transport_report,'typed-transport-qualified.json'),transport_module,ROOT)
            self.data['old_prerequisite_pins']=dict(Reader=ADAPTER,Lease=pre.LEASE_GATE,transport=TRANSPORT,
                basis='Old separate producing revisions retained; new provider/client checks use the new current Core tools.')
            self.transport=self.out/'transport/result.c'
            self.retain(self.transport,self.bind(TRANSPORT,PACKET+'transport/result.c'),role='qualified-typed-two-result-transport')
            self.observer=self.out/'observer-tree'/ADIR/'observer.c'
            for path in (ADIR+'observer.c',OLD+'observer.c'):
                self.retain(self.out/'observer-tree'/path,self.bind(ADAPTER,path),role='qualified-physical-REPORT-observer')
            for row in self.rows:
                adapter._legacy.validate_script(row['provider'])
                key=row['provider_kind']+':'+codec.canonical(row['provider'])
                if key in self.scripts:continue
                kind=row['provider_kind'];ident='script-'+str(len(self.scripts)).zfill(2)
                source=reader if kind=='reader' else lease
                transformed=adapter.transform_provider(source,row['provider'])
                changes=positive.raw_leaf_projection(source,transformed,adapter._legacy)
                script=dict(id=ident,kind=kind,controls=row['provider'],path=self.out/'scripted'/ident/'provider.vive')
                self.retain(script['path'],transformed,role='reversible-raw-leaf-only-script',provider=kind)
                self.data['raw_leaf_projections'].append(self.normalize(dict(id=ident,provider=kind,controls=row['provider'],changes=changes)))
                self.scripts[key]=script
            for policy in ('keep','replace'):
                for template,public_entries in admission.MODULES.items():
                    selected_entries=[e for e in public_entries if any(row['template']==template and row['entry']==e for row in self.rows)]
                    if not selected_entries:continue
                    revision=admission.ADDITIONS if template.startswith('additions/') else admission.FREEZE
                    text=admission.expand(self.bind(revision,PACKET+template),policy)
                    ident=template.removesuffix('.vive.in').replace('/','-')+'-'+policy
                    source=dict(id=ident,path=self.out/'sources'/(ident+'.vive'),text=text,template=template,policy=policy,
                        provider='lease' if template=='lease.vive.in' else 'reader',api=admission.public_api(text,public_entries))
                    self.retain(source['path'],text,role='fresh-unchanged-policy-Source',policy=policy);self.sources.append(source)
                    for entry in selected_entries:
                        rows=[r for r in self.rows if r['template']==template and r['entry']==entry]
                        arity=len(source['api']['functions'][entry]['parameters'])
                        require(all(len(r['inputs'])==arity for r in rows),'frozen input/declaration width mismatch')
                        for style in ('inline','shared'):
                            name=ident+'-'+entry+'-'+style;directory=self.out/'units'/name;groups=[]
                            for key,script in self.scripts.items():
                                part=[r for r in rows if r['provider_kind']+':'+codec.canonical(r['provider'])==key]
                                if part:groups.append(dict(script=script,rows=part,path=self.out/'reference'/name/script['id']/'client.vive'))
                            self.units.append(dict(id=name,directory=directory,core=directory/'generated.vive',source=source,
                                entry=entry,style=style,arity=arity,rows=rows,groups=groups))
            require(len(self.sources)==10 and len(self.units)==20 and len(self.scripts)==6 and
                sum(len(u['rows']) for u in self.units)==36 and sum(len(u['groups']) for u in self.units)==28,'selected9 grouping changed')
            self.plan=selected.plan(self,latch);self.data['planned_actors']=self.normalize(self.plan);self.save()

        def run(self,spec):
            text=positive.Qualifier.run(self,spec)
            if spec['kind']=='snapshot' and spec['subject'] in ('client','projection'):
                unit=next(u for u in self.units if u['id']==spec['unit'])
                value=rt.decode(text);codec.check_core_abi(value['interface'],unit['arity'])
                facts=selected.callable_metadata(value['interface'],unit['arity'],unit['style'])
                self.data['value_input_products'].append(self.normalize(dict(label=spec['label'],path=spec['path'],actual=facts)))
                self.save()
            return text
    return Receiver


def seal(r):
    require(r.data['validated_stages']==[s['label'] for s in r.plan] and len(r.declared)==len(r.plan)==434,
        'missing/reordered selected actor')
    for actual,declared in zip(r.data['commands'],r.declared):
        require(actual['outcome']=='completed' and all(actual[k]==v for k,v in declared.items()),'changed declared actor')
    for key,count in [('projections',28),('payload_products',20),('grant_refusals',60),('cleanup',60),
                      ('value_input_products',48),('APIs',10)]:
        require(len(r.data[key])==count,'incomplete selected '+key)
    for backend,count in [('Reference',36),('native',108)]:
        require(sum(o['backend']==backend for o in r.data['observations'])==count,'incomplete selected observations')
    require(r.data['first_failure'] is None and r.data['failures']==[] and r.data['remaining_outputs']==[] and
        all(c['removed'] is True and c['absent'] is True and c['consumers']==[] for c in r.data['cleanup']),
        'failed or unretired selected replay')
    require(r.data['coverage']==selected.COVERAGE,'changed selected coverage')
    for row in r.data['files']:
        require(r.norm(r.regular(r.physical(row['path'])))==row['text'],'retained selected evidence changed')
    r.data['status']=PASSED;r.save()


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision','core-tools-built-from','core-source-review','lake','build-report',
                 'reader-adapter-report','lease-adapter-report','transport-report','artifacts'):
        p.add_argument('--'+name,required=True,type=Path if name.endswith('report') or name=='artifacts' else str)
    p.add_argument('--cc',default='/usr/sbin/clang');args=p.parse_args(argv)
    runtime=load(ROOT/PACKET/'runtime.py','_package_selected_public_execute')
    latch=load(ROOT/runtime.LATCH,'_package_selected_latch')
    positive=load(ROOT/runtime.POSITIVE,'_package_selected_retirement');rt=positive.rt
    admission=load(ROOT/PACKET/'admission.py','_package_selected_declarations')
    codec=load(ROOT/PACKET/'runtime_codecs.py','_package_selected_literals')
    pre=load(ROOT/PACKET/'runtime_prerequisites.py','_package_selected_prerequisites')
    processes=load(ROOT/latch.PROCESS,'_package_selected_processes')
    rt.immutable(args.source_revision);rt.immutable(args.core_tools_built_from)
    tools=dict(python=rt.executable(sys.executable),lake=rt.executable(args.lake),cc=rt.executable(args.cc))
    r=receiver_class(runtime,latch,positive,admission,codec,pre)(args,tools,processes);error=None
    try:
        r.guard('initial');r.setup();runtime.execute(r,latch,positive,admission)
    except BaseException as exc:
        error=exc;r.fail(exc,getattr(r,'current_stage','setup'))
    finally:
        for binary in r.owned:
            if binary.exists() or binary.is_symlink():
                try:r.retire(binary,'failure-finalization')
                except BaseException as exc:
                    if error is None:error=exc
                    r.fail(exc,'retirement')
        r.data['remaining_outputs']=[r.norm(p) for p in r.owned if p.exists() or p.is_symlink()]
        r.data['recovered_bytes']=sum(c['bytes'] for c in r.data['cleanup'])
        r.data['recovered_allocated_bytes']=sum(c['allocated_bytes'] for c in r.data['cleanup'])
        try:r.guard('final')
        except BaseException as exc:
            if error is None:error=exc
            r.fail(exc,'final-guard')
        r.save()
    if error is not None:raise error
    try:seal(r)
    except BaseException as exc:r.fail(exc,'seal');raise
    print(json.dumps(dict(status=PASSED,coverage=r.data['coverage'],actual_Core_build=selected.CORE_BUILD)))


if __name__=='__main__':main()
