#!/usr/bin/env python3
"""Fresh Source-only owner regression after a latch change; no cost measurement.

Intended public path: surface/tests/count-iteration/latch/owner_regression.py.
All answers are the unchanged original20 and informed36 literal contracts.
"""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import resource
import stat
import sys

sys.dont_write_bytecode=True
if len(sys.argv)>1 and sys.argv[1]=='--_exec':
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    os.execv(sys.argv[2],sys.argv[2:])

ROOT=next(p for p in Path(__file__).resolve().parents
          if (p/'AGENTS.md').is_file() and (p/'surface/vive').is_file())
LATCH='surface/tests/count-iteration/latch/runtime.py'
PUBLIC='surface/tests/count-iteration/latch/owner_regression.py'
POSITIVE='surface/authoring/count-resource/runtime.py'
HERE='surface/authoring/count-resource/'
OLD='surface/tests/resources/count-iteration/'
BASE='7a9aa1b858579e54110695b1252e3bf868365551'
BOUNDARY='4ae304636052fab711414f4c5d3c43a6e1f46b68'
ADAPTER='5d082c9142a4f1dfafbf8233c9741bfcb844e050'
PROFILE='cost-close-payload-v1'
PASSED='passed-fresh-Source-owner56-inline-shared'
FAILED='failed-fresh-Source-owner-regression'


def require(value,message):
    if not value: raise ValueError(message)


def load(path,name):
    import importlib.util
    require(path.resolve()==path and not path.is_symlink(),'redirected helper')
    spec=importlib.util.spec_from_file_location(name,path)
    require(spec is not None and spec.loader is not None,'missing helper loader')
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module;spec.loader.exec_module(module)
    require(Path(module.__file__).resolve()==path,'loaded helper origin changed')
    return module


def groups(original,boundaries,contract,reference):
    rows=[]
    for cohort,items in (('original20',original['cases']),('informed36',boundaries['cases'])):
        for source in items:
            row=deepcopy(source);row['cohort']=cohort
            require(row['entry'] in ('run','early') and len(row['inputs'])==3,'invalid entry/arity')
            require(all(type(n) is int and 0<=n<2**64 for n in row['inputs']),'invalid uint64 input')
            reference.validate_script(row['provider'])
            answer=row['expected_public']
            require(type(answer['ok']) is bool and answer['fault'] is None and
                len(answer['words'])==(3 if answer['ok'] else 0) and
                all(type(n) is int and 0<=n<2**64 for n in answer['words']),
                'invalid original public literal')
            row['Reference_literal']=dict(inputs=row['inputs'],**answer)
            require(row.get('expected_reference',row.get('expected_Reference'))==row['Reference_literal'],
                    'frozen Reference and public literals disagree')
            row['native_literal']=(contract.native_expected(row) if cohort=='original20'
                                   else deepcopy(row['expected_native']))
            if cohort=='informed36':
                require(row['native_argv']==contract.native_arguments(row),'boundary argv changed')
            rows.append(row)
    require(len(original['cases'])==20 and len(boundaries['cases'])==36 and
            boundaries['required_adapter_profile']==PROFILE and
            len({r['id'] for r in rows})==56,'changed immutable56 histories')
    scripts={};units=[]
    for row in rows:
        key=json.dumps(row['provider'],sort_keys=True,separators=(',',':'))
        if key not in scripts: scripts[key]=dict(id='provider-'+str(len(scripts)).zfill(2),controls=row['provider'])
    for style in ('inline','shared'):
        for entry in ('run','early'):
            selected=[r for r in rows if r['entry']==entry]
            partitions=[]
            for key,script in scripts.items():
                items=[r for r in selected if json.dumps(r['provider'],sort_keys=True,separators=(',',':'))==key]
                if items: partitions.append(dict(script=script,rows=items))
            units.append(dict(id=style+'-'+entry,style=style,entry=entry,rows=selected,groups=partitions))
    require(len(scripts)==14 and len(units)==4 and sum(len(u['groups']) for u in units)==38,
            'changed source-only owner grouping')
    return rows,scripts,units


def check_reference(actual,rows,same):
    same(actual,[row['Reference_literal'] for row in rows],
         'fresh Reference owner literals differ or true Fault was coerced')


def check_native(actual,row,same):
    same(actual,row['native_literal'],'physical FILE/token/event/owner/output literal mismatch')


def check_denial(result,provider):
    require(type(result.returncode) is int and result.returncode==1 and not result.stdout and
            'requires host trust for declaring module '+repr(str(provider)) in result.stderr,
            'foreign authority denial changed or became another process error')


def reference_projection(text,original,projected,provider,replacement,rt):
    result,changes=rt.project_imports(text,str(original),str(projected),str(provider),str(replacement))
    require(len(changes)==1,'Reference projection changed unexpected imports')
    return result,changes


def receiver_class(latch,positive):
    rt=positive.rt
    Base=latch.receiver_class(positive)
    class Receiver(Base):
        def __init__(self,args,tools,processes,abi):
            args.phase='owner-regression'
            args.fixture_revision=BASE
            super().__init__(args,tools,processes,abi)
            self.data.update(format='fresh-Source-owner-regression-1',status='running',
                fixture_revision=BASE,boundary_revision=BOUNDARY,adapter_revision=ADAPTER,
                adapter_profile=PROFILE,Source_emissions=0,projections=[],grant_refusals=[],
                limits='Fresh Source-only finite owner/payload/cleanup regression. Original20 and '
                'informed36 are unchanged. Scripted Reference is not physical FILE evidence. '
                'No manual Core, source-cost, general resource, native-proof or performance claim.')
            self.save()

        def fail(self,error,stage):
            item=dict(stage=stage,type=type(error).__name__,message=self.norm(error))
            if self.data['first_failure'] is None:self.data['first_failure']=deepcopy(item)
            self.data['failures'].append(item);self.data['status']=FAILED;self.save()

        def receipt(self,path,name):
            path=path.absolute();s=path.lstat()
            require(path.resolve()==path and stat.S_ISREG(s.st_mode) and s.st_uid==os.getuid(),
                    'unsafe prerequisite receipt')
            text=path.read_text()
            self.receipts[path]=(text,[s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,stat.S_IMODE(s.st_mode)])
            self.retain(self.out/'prerequisites'/name,text,role='separate-reviewed-prerequisite')
            return rt.decode(text)

        def setup(self):
            rt.same(self.args.core_tools_built_from,latch.CORE_BUILD,'unreviewed actual Core build')
            rt.same(self.git('rev-parse',latch.CORE_BUILD+':core').strip(),latch.CORE_TREE,'Core build tree changed')
            delta=self.git('diff','--name-only',latch.CORE_BUILD,self.args.source_revision,'--','core').splitlines()
            require(set(delta)<=set(['core/spec/SPEC.md','core/spec/SPEC.html']),'Core implementation changed')
            self.data['reviewed_core_delta']=delta
            own=PUBLIC
            helpers=[own,LATCH,POSITIVE,latch.OLD,latch.PROCESS,latch.ABI,latch.REFERENCE,
                     OLD+'reference.py',HERE+'adapters.py']
            for path in helpers:self.bind(self.args.source_revision,path)
            self.data['helper_inventory']=helpers
            for path in ('core','surface/compiler','surface/tools','surface/vive'):
                self.data['source_objects'][path]=self.git('rev-parse',self.args.source_revision+':'+path).strip()
            self.input_dir=self.out/'inputs'
            source=self.bind(BASE,OLD+'legacy/candidate.vive')
            provider=self.bind(BASE,OLD+'preserved/provider.vive')
            old=self.bind(BASE,OLD+'legacy/observations.json')
            bounds=self.bind(BOUNDARY,HERE+'boundaries/cases.json')
            self.source=self.input_dir/'source.vive';self.provider=self.input_dir/'provider.vive'
            for path,text,role in ((self.source,source,'unchanged-Surface-Source'),
                (self.provider,provider,'unchanged-exact-foreign-provider'),
                (self.input_dir/'original20.json',old,'unchanged-original20'),
                (self.input_dir/'boundaries36.json',bounds,'unchanged-informed36')):
                self.retain(path,text,role=role)
            self.adapter=latch.load(ROOT/HERE/'adapters.py','_fresh_owner_qualified_adapter')
            require(Path(self.adapter._legacy.__file__).resolve()==ROOT/OLD/'reference.py',
                    'wrong scripted leaf helper origin')
            adapter=self.receipt(self.args.adapter_report,'adapter-qualified.json')
            require(adapter['format']=='count-resource-cost-adapter-qualification-1' and
                    adapter['status']=='passed-direct-raw-leaf-controls' and adapter['failures']==[] and
                    adapter['source_revision']==ADAPTER,'adapter prerequisite is not the qualified profile')
            for path,text in adapter['inputs'].items():
                rt.same(text,self.bind(ADAPTER,path),'qualified adapter input changed')
            require(len(adapter['inputs'])==12,'adapter input inventory changed')
            positive.validate_adapter_receipt(adapter,self.tools,self.adapter,ROOT)
            self.data['adapter_prerequisite']=dict(source_revision=ADAPTER,
                recorded_Core=adapter['actual_core_tools_built_from'],commands=65,observations=34,
                scope='Historical adapter qualification; no historical inode/build requirement on this replay.')
            self.observer=self.out/'observer-tree'/HERE/'observer.c'
            for path in (HERE+'observer.c',OLD+'observer.c'):
                self.retain(self.out/'observer-tree'/path,self.bind(ADAPTER,path),role='qualified-physical-observer')
            build=self.receipt(self.args.build_report,'actual-Core-build.json')
            rt.same((build['status'],build['source_revision'],build['actual_core_tools_built_from'],
                build['core_tree'],build['targets'],build['failures']),
                ('built-current-integrated-Core',latch.CORE_BUILD,latch.CORE_BUILD,
                 latch.CORE_TREE,latch.BUILD_TARGETS,[]),'actual integrated Core provenance changed')
            rt.same([c['target'] for c in build['commands']],latch.BUILD_TARGETS,'missing actual build target')
            require(all(c['outcome']=='completed' and c['returncode']==0 for c in build['commands']),
                    'incomplete actual integrated Core build')
            for command in build['commands']:
                rt.same(command['argv'][1:],['build',command['target']],
                        'actual build receipt target/command mismatch')
            self.data['build_provenance_review']=dict(source=latch.CORE_BUILD,core_tree=latch.CORE_TREE,
                scope='Explicit owner-reviewed build receipt, source delta and guarded current tools; no new build or cryptographic source-build claim.')
            self.rows,self.scripts,self.units=groups(rt.decode(old),rt.decode(bounds),self.abi,self.adapter._legacy)
            for script in self.scripts.values():
                text=self.adapter.transform_provider(provider,script['controls'])
                script['changes']=positive.raw_leaf_projection(provider,text,self.adapter._legacy)
                script['path']=self.out/'scripted'/script['id']/'provider.vive'
                self.retain(script['path'],text,role='scripted-raw-leaf-provider',provider=script['id'])
            self.data['raw_leaf_projections']=self.normalize([dict(id=s['id'],path=str(s['path']),
                controls=s['controls'],changes=s['changes']) for s in self.scripts.values()])
            for unit in self.units:
                unit['directory']=self.out/'units'/unit['id'];unit['core']=unit['directory']/'generated.vive'
                for group in unit['groups']:
                    group['path']=self.out/'reference'/unit['id']/group['script']['id']/'client.vive'
            self.plan=plan(self,latch)
            self.data['planned_actors']=self.normalize(self.plan)
            self.data['coverage']=dict(commands=528,original_histories=20,informed_histories=36,
                entries=2,styles=2,Source_checks=1,APIs=3,Source_emissions=4,maps=4,
                scripted_providers=14,Core_admissions=58,Core_snapshots=58,
                Reference_batches=38,Reference=112,native=336,C_exports=4,C_builds=12,
                retirements=12,foreign_grant_refusals=12,manual_Core=0)
            self.initial_files=[x['path'] for x in self.data['files']];self.save()

        def run(self,spec):
            if spec['kind']!='grant-denial':return super().run(spec)
            self.guard('before:'+spec['label'])
            argv=list(map(str,spec['argv']))
            command=dict(label=spec['label'],kind='grant-denial',argv=argv,
                launcher_argv=[self.tools['python'],str(Path(__file__).resolve()),'--_exec',*argv],
                cwd=str(ROOT),timeout=300,environment=deepcopy(latch.ENV),outcome='attempted')
            self.data['commands'].append(command);self.save()
            try:
                result=self.h['processes'].run_process(command['launcher_argv'],cwd=ROOT,
                    timeout=300,env={**os.environ,**latch.ENV})
            except BaseException as error:
                command.update(outcome='exception',message=self.norm(error),
                    stdout=self.norm(getattr(error,'stdout','') or ''),
                    stderr=self.norm(getattr(error,'stderr','') or ''));self.save();raise
            command.update(outcome='completed',returncode=result.returncode,
                stdout=self.norm(result.stdout),stderr=self.norm(result.stderr));self.save()
            self.guard('after:'+spec['label'])
            check_denial(result,self.provider)
            self.data['grant_refusals'].append(dict(unit=spec['unit'],category=spec['category']))
            return result.stdout

    return Receiver


def options(r):
    return ['--core-library',str(r.provider),'--lake',r.tools['lake'],'--core-query','compiled']


def plan(r,latch):
    specs=[];core=ROOT/'core/.lake/build/bin';surface=[r.tools['python'],ROOT/'surface/vive']
    def add(label,kind,argv,**facts):specs.append(dict(label=label,kind=kind,argv=list(map(str,argv)),**facts))
    def snapshot(label,path,subject,**facts):
        add(label+'-check','admit',[core/'vive','check',path],path=str(path),subject=subject,**facts)
        add(label+'-snapshot','snapshot',[core/'declarations','--snapshot',path],path=str(path),subject=subject,**facts)
    add('lean-version','version',[r.tools['lake'],'env','lean','--version'],cwd=str(ROOT/'core'))
    add('cc-version','version',[r.tools['cc'],'--version'])
    snapshot('provider-before',r.provider,'provider')
    add('Source-check','Source-check',[*surface,'check',r.source,*options(r)])
    for entry in (None,'run','early'):
        add('Source-api-'+(entry or 'full'),'api',
            [*surface,'api',r.source,*(['--entry',entry] if entry else []),*options(r)],entry=entry)
    for script in r.scripts.values():snapshot(script['id'],script['path'],'script')
    for unit in r.units:
        ident=unit['id'];directory=unit['directory']
        add(ident+'-emit','emit',[*surface,'emit-core-export',r.source,'--entry',unit['entry'],
            '--calls',unit['style'],'--export-name','surface_export','--output',unit['core'],
            '--map',directory/'source-map.json',*options(r)],unit=ident)
        snapshot(ident,unit['core'],'client',unit=ident)
        for group in unit['groups']:
            label=ident+'-'+group['script']['id']
            snapshot(label,group['path'],'projection',unit=ident,group=group['script']['id'],project=True)
            add(label+'-Reference','Reference',[r.tools['lake'],'env','lean','--run',ROOT/latch.REFERENCE,
                group['path'],'surface_export',*(','.join(map(str,row['inputs'])) for row in group['rows'])],
                cwd=str(ROOT/'core'),unit=ident,group=group['script']['id'])
        export=[core/'nativeC','export',unit['core'],'surface_export','vive_loop']
        for category,extra in [('missing',[]),('Surface-path',['--trust-foreign-module',r.source]),
                              ('importing-client',['--trust-foreign-module',unit['core']])]:
            add(ident+'-'+category+'-grant-denial','grant-denial',[*export,*extra],unit=ident,category=category)
        add(ident+'-export','export',[*export,'--trust-foreign-module',r.provider],unit=ident)
        for mode,flags in latch.MODES.items():
            binary=directory/(mode+'.bin')
            add(ident+'-'+mode+'-build','build',[r.tools['cc'],'-std=c11',*flags,
                '-DVIVE_OBSERVER_REPORT','-I',ROOT/'core/runtime',directory/'generated.c',r.observer,
                '-o',binary],unit=ident,binary=str(binary))
            for index,row in enumerate(unit['rows']):
                add(ident+'-'+mode+'-'+row['id'],'native',
                    [binary,*map(str,r.abi.native_arguments(row))],unit=ident,case=row['id'],
                    binary=str(binary),retire=index==len(unit['rows'])-1)
    snapshot('provider-after',r.provider,'provider-after')
    require(len(specs)==len({x['label'] for x in specs})==528,'changed bounded owner replay plan')
    return specs


def execute(r,latch,positive):
    rt=positive.rt;provider_interface=None;interfaces={}
    for spec in r.plan:
        r.current_stage=spec['label'];unit=next((u for u in r.units if u['id']==spec.get('unit')),None)
        group=next((g for g in unit['groups'] if g['script']['id']==spec.get('group')),None) if unit else None
        if spec['kind']=='emit':unit['directory'].mkdir(mode=0o700,parents=True,exist_ok=False)
        if spec.get('project') and spec['kind']=='admit':
            text,changes=reference_projection(r.regular(unit['core']),unit['core'],group['path'],
                r.provider,group['script']['path'],rt)
            r.retain(group['path'],text,role='fresh-product-import-only-Reference-projection',unit=unit['id'])
            r.data['projections'].append(r.normalize(dict(original=str(unit['core']),
                projected=str(group['path']),replacement=str(group['script']['path']),changes=changes,
                fresh_Source_product=True,Source_emission=False)))
        text=r.run(spec);kind=spec['kind']
        if kind=='Source-check':
            value=rt.decode(text);rt.same((value['status'],value['profile'],value['core_admission']),
                ('checked','scalar-0','not-run'),'Source admission boundary changed')
        elif kind=='api':
            value=rt.decode(text);rt.same(value,positive.api_literal(spec['entry']),'unchanged owner API changed')
            r.data['APIs'].append(dict(entry=spec['entry'],actual=value))
        elif kind=='emit':
            rt.same(text,'','file emission wrote stdout')
            r.retain(unit['core'],role='fresh-owning-Surface-product',unit=unit['id'])
            r.retain(unit['directory']/'source-map.json',role='actual-owning-Source-map',unit=unit['id'])
            mapping=rt.decode(r.regular(unit['directory']/'source-map.json'))
            require(mapping['source']=='source.vive' and mapping['mappings'],'missing fresh Source map')
            r.data['Source_emissions']+=1
        elif kind=='snapshot':
            value=r.normalize(rt.decode(text));path=r.norm(spec['path'])
            rt.same((value['version'],value['entry']),(1,path),'checked graph identity changed')
            rt.same(value['sources'],rt.checked_sources(path,r.data['files']),'snapshot closure changed')
            if spec['subject']=='provider':provider_interface=value['interface']
            elif spec['subject'] in ('script','provider-after'):
                rt.same(value['interface'],provider_interface,'provider/script interface changed')
            else:
                r.abi.check_abi(value['interface'],dict(style=unit['style'],rows=unit['rows'],outputs=3))
                if spec['subject']=='client':interfaces[unit['id']]=value['interface']
                else:rt.same(value['interface'],interfaces[unit['id']],'import-only projection changed ABI')
        elif kind=='Reference':
            actual=[rt.decode(line) for line in text.splitlines()]
            check_reference(actual,group['rows'],rt.same)
            for row,value in zip(group['rows'],actual):
                r.data['observations'].append(dict(backend='Reference',unit=unit['id'],cohort=row['cohort'],
                    case=row['id'],actual=value))
        elif kind=='export':
            rt.check_c_abi(text,dict(rows=unit['rows'],outputs=3))
            r.retain(unit['directory']/'generated.c',text,role='actual-owner-nativeC-export',unit=unit['id'])
        elif kind=='native':
            row=next(x for x in unit['rows'] if x['id']==spec['case']);value=rt.decode(text)
            check_native(value,row,rt.same)
            r.data['observations'].append(dict(backend='native',unit=unit['id'],mode=Path(spec['binary']).stem,
                cohort=row['cohort'],case=row['id'],actual=value))
            if spec['retire']:r.retire(Path(spec['binary']),spec['label'])
        elif kind=='build':
            rt.same(text,'','C compiler wrote stdout')
            require(Path(spec['binary']) in r.binary_facts,'successful build lacks owned output identity')
        elif kind=='admit':require(text.startswith('checked '),'missing actual Core admission')
        elif kind=='version':require(bool(text.strip()),'missing actual tool version')
        r.validated.append(spec['label']);r.data['validated_stages'].append(spec['label']);r.save()


def finish(r,rt):
    rt.same(r.data['validated_stages'],[x['label'] for x in r.plan],'missing validated actor')
    require(len(r.data['commands'])==528 and r.data['Source_emissions']==4 and len(r.data['APIs'])==3 and
        len(r.data['projections'])==38 and len(r.data['grant_refusals'])==12 and
        sum(x['backend']=='Reference' for x in r.data['observations'])==112 and
        sum(x['backend']=='native' for x in r.data['observations'])==336 and len(r.data['cleanup'])==12 and
        r.data['failures']==[] and r.data['first_failure'] is None and r.data['remaining_outputs']==[],
        'incomplete fresh owner regression')
    for row in r.data['cleanup']:
        require(row['removed'] is True and row['absent'] is True and row['consumers']==[],
                'unfinished native retirement')
    for row in r.data['files']:
        rt.same(r.norm(r.regular(r.physical(row['path']))),row['text'],'retained artifact bytes changed')
    r.data['status']=PASSED;r.save()


def main(argv=None):
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('artifacts','source-revision','core-tools-built-from','build-report','adapter-report','lake'):
        parser.add_argument('--'+name,required=True,
            type=Path if name in ('artifacts','build-report','adapter-report') else str)
    parser.add_argument('--cc',default='clang');args=parser.parse_args(argv)
    require(Path(__file__).resolve()==ROOT/PUBLIC,
            'promote and commit the reviewed draft at '+PUBLIC+' before qualification')
    latch=load(ROOT/LATCH,'_owner_fresh_latch_receiver')
    positive=load(ROOT/POSITIVE,'_owner_fresh_public_utilities');rt=positive.rt
    for name in ('source_revision','core_tools_built_from'):rt.immutable(getattr(args,name))
    processes=load(ROOT/latch.PROCESS,'_owner_fresh_processes')
    abi=load(ROOT/latch.ABI,'_owner_fresh_ABI')
    tools=dict(python=rt.executable(sys.executable),lake=rt.executable(args.lake),cc=rt.executable(args.cc))
    r=receiver_class(latch,positive)(args,tools,processes,abi);r.rt=rt;error=None
    try:r.guard('initial');r.setup();execute(r,latch,positive)
    except BaseException as exc:error=exc;r.fail(exc,getattr(r,'current_stage','setup'))
    finally:
        for binary in r.owned:
            if binary.exists() or binary.is_symlink():
                try:r.retire(binary,'failure-finalization')
                except BaseException as exc:
                    if error is None:error=exc
                    r.fail(exc,'cleanup')
        r.data['remaining_outputs']=[r.norm(p) for p in r.owned if p.exists() or p.is_symlink()]
        r.data['recovered_bytes']=sum(x['bytes'] for x in r.data['cleanup'])
        r.data['recovered_allocated_bytes']=sum(x['allocated_bytes'] for x in r.data['cleanup'])
        try:r.guard('final')
        except BaseException as exc:
            if error is None:error=exc
            r.fail(exc,'final-guard')
        r.save()
    if error is not None:raise error
    try:finish(r,rt)
    except BaseException as exc:r.fail(exc,'completion');raise
    print(json.dumps(dict(status=PASSED,coverage=r.data['coverage'],
        recovered_allocated_bytes=r.data['recovered_allocated_bytes'])))
    return 0


if __name__=='__main__':raise SystemExit(main())
