#!/usr/bin/env python3
"""Fresh bounded Lease raw-leaf prerequisite; no R2 Source client or costs.

Draft only until reviewed, promoted and committed at PUBLIC. Expected values
are exclusively the immutable existing adapter cases and exact fault mapping.
"""
import argparse
from copy import deepcopy
import importlib.util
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
PUBLIC='surface/tests/resources/count-iteration/scopes/qualify_lease_adapter.py'
LEASE='surface/tests/resources/count-iteration/scopes/providers/lease.vive'
PROVIDER='d36702a1ae9e5620c516fc8e87aa2e2b0776ca2d'
ADAPTER='5d082c9142a4f1dfafbf8233c9741bfcb844e050'
BASE='7a9aa1b858579e54110695b1252e3bf868365551'
CORE='b9856e35ba97a1109aade6c564c20d1576bc0a89'
CORE_TREE='35c477e36eb97ba587b1a1729385b50a2d89c241'
REVIEW='d9cefe1b98b08d908433bfe20e99a087be62404a'
CORE_DELTA=['core/spec/SPEC.html','core/spec/SPEC.md',
    'core/tests/integration/host_text/README.md','core/tests/integration/host_text/check.py',
    'core/tests/integration/host_text/driver.rs','core/tests/integration/host_text/equal.vive',
    'core/tests/integration/host_text/record.vive','core/tests/integration/host_text/record_driver.rs']
LATCH='surface/tests/count-iteration/latch/runtime.py'
POSITIVE='surface/authoring/count-resource/runtime.py'
HERE='surface/authoring/count-resource/'
OLD='surface/tests/resources/count-iteration/'
PROFILE='cost-close-payload-v1'
PASSED='passed-fresh-Lease-direct-raw-leaf-controls'
FAILED='failed-fresh-Lease-direct-raw-leaf-controls'


def require(value,message):
    if not value:raise ValueError(message)


def load(path,name):
    require(path.resolve()==path and not path.is_symlink(),'redirected helper')
    spec=importlib.util.spec_from_file_location(name,path)
    require(spec is not None and spec.loader is not None,'missing helper loader')
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module;spec.loader.exec_module(module)
    require(Path(module.__file__).resolve()==path,'loaded helper origin changed')
    return module


def rename_provider(text):
    """Exact four-declaration alpha change; applies before or after raw substitution."""
    pairs=[('resource Reader handle:word','resource Lease handle:word'),
        ('proc open_reader in resource?:Reader data?:word ok resource data err data',
         'proc acquire_lease in resource?:Lease data?:word ok resource data err data'),
        ('proc read_reader in resource:Reader data?:word ok resource data err resource data',
         'proc pulse_lease in resource:Lease data?:word ok resource data err resource data'),
        ('proc close_reader in resource:Reader data?:word ok data err data',
         'proc release_lease in resource:Lease data?:word ok data err data')]
    lines=text.splitlines(keepends=True);changes=[]
    for before,after in pairs:
        before+='\n';after+='\n'
        require(lines.count(before)==1,'missing/duplicate exact Reader alpha declaration')
        index=lines.index(before);lines[index]=after
        changes.append(dict(line=index+1,before=before,after=after))
    result=''.join(lines);restored=result.splitlines(keepends=True)
    for change in changes:
        require(restored[change['line']-1]==change['after'],'alpha reverse anchor changed')
        restored[change['line']-1]=change['before']
    require(''.join(restored)==text,'alpha change touched other bytes')
    return result,changes


def checked_lease(interface,probed=False):
    """Declaration obligations from the preserved provider/probe sources, not outputs."""
    names=['acquire_lease','pulse_lease','release_lease']+(['close_probe','fake_close'] if probed else [])
    require([p['name'] for p in interface['procedures']]==names,'Lease/probe public declaration set changed')
    for proc,mask in zip(interface['procedures'],[(False,True,False),(True,True,True),(True,False,False)]):
        require(all(not proc[k] for k in ('params','keyParams','orderParams')),'generic Lease operation')
        a,b=proc['formals']
        require(a['ty']==dict(kind='nominal',name='Lease',arguments=[]) and
                all(type(a[k]) is bool for k in ('entry','ok','err')) and
                (a['entry'],a['ok'],a['err'])==mask,'Lease occupancy/type changed')
        require(b['ty']==dict(kind='word') and all(type(b[k]) is bool for k in ('entry','ok','err')) and
                (b['entry'],b['ok'],b['err'])==(False,True,True),
                'raw payload transport changed')
        require(all(all(f.get(k) is None for k in ('loanFrom','loanFromAny','pairedFrom'))
                    for f in proc['formals']),'unexpected Lease operation dependency')
    nominals=interface['nominals']
    require(len(nominals)==1 and nominals[0]['name']=='Lease' and nominals[0]['resource'] is True and
            nominals[0]['constructible'] is False and nominals[0]['fields']==[] and
            nominals[0]['anchor'] is None and not nominals[0]['params'] and
            nominals[0]['hostOwned'] is False,'Lease opacity changed')
    if probed:
        for proc,count in zip(interface['procedures'][3:],[3,1]):
            require(all(not proc[k] for k in ('params','keyParams','orderParams')) and
                    len(proc['formals'])==count,'raw probe arity/generic shape changed')
            require(all(f['ty']==dict(kind='word') and (f['entry'],f['ok'],f['err'])==(False,True,False)
                        for f in proc['formals']),'raw probe output masks changed')


def receiver_class(latch,positive):
    rt=positive.rt;Base=latch.receiver_class(positive)
    class Receiver(Base):
        def __init__(self,args,tools,processes):
            args.phase='Lease-raw-adapter';args.fixture_revision=PROVIDER
            super().__init__(args,tools,processes,None)
            self.data.update(format='fresh-Lease-raw-adapter-qualification-1',status='running',
                actual_core_tools_built_from=CORE,adapter_revision=ADAPTER,provider_revision=PROVIDER,
                first_failure=None,alpha_commutations=[],macro_refusals=[],
                language_client_executed=False,Source_executed=False,counts_executed=False,
                limits='Fresh direct raw-leaf gate only. Native probe calls unchanged vloop callbacks; '
                'Reference probes run inside the new declaring Lease module. No R2 Source client, '
                'Lease native-wrapper execution, Result transport, token, speed or native-proof claim.')
            self.save()

        def fail(self,error,stage):
            super().fail(error,stage);self.data['status']=FAILED;self.save()

        def guard(self,phase):
            super().guard(phase)
            rt.same(self.git('status','--porcelain','--',PUBLIC,LEASE,HERE),'','dirty raw-gate dependency')

        def setup(self):
            rt.same(self.args.core_tools_built_from,CORE,'unreviewed actual Core build')
            rt.same(self.git('rev-parse',CORE+':core').strip(),CORE_TREE,'actual build tree changed')
            delta=self.git('diff','--name-only',CORE,self.args.source_revision,'--','core').splitlines()
            rt.same(delta,CORE_DELTA,'Core changed beyond the exact reviewed docs/test delta')
            for path in delta:
                rt.same(self.git('rev-parse',self.args.source_revision+':'+path).strip(),
                        self.git('rev-parse',REVIEW+':'+path).strip(),'reviewed Core delta blob changed')
            self.data['reviewed_core_delta']=dict(paths=delta,review_revision=REVIEW)
            self.data['source_objects']['core']=self.git('rev-parse',self.args.source_revision+':core').strip()
            for path in (PUBLIC,LATCH,POSITIVE,latch.OLD,latch.PROCESS,latch.REFERENCE):
                self.bind(self.args.source_revision,path)
            paths=[HERE+n for n in ('adapters.py','observer.c','adapter-probe.c',
                'adapter-probe.vive.inc','adapter-cases.json','adapter-fault-mapping.json')]
            paths += [OLD+'observer.c',OLD+'reference.py']
            self.inputs={p:self.bind(ADAPTER,p) for p in paths}
            reader=self.bind(BASE,OLD+'preserved/provider.vive');lease=self.bind(PROVIDER,LEASE)
            renamed,changes=rename_provider(reader);rt.same(renamed,lease,'Lease is not exact four-line alpha change')
            self.data['provider_alpha']=changes
            self.provider=self.out/'lease-original.vive';self.retain(self.provider,lease,role='exact-declaring-Lease-provider')
            for path,text in self.inputs.items():self.retain(self.out/'tree'/path,text,role='unchanged-frozen-raw-gate-input')
            self.adapter=load(ROOT/HERE/'adapters.py','_fresh_Lease_qualified_adapter')
            require(Path(self.adapter._legacy.__file__).resolve()==ROOT/OLD/'reference.py','wrong raw helper origin')
            report=self.args.build_report.absolute();s=report.lstat()
            require(report.resolve()==report and stat.S_ISREG(s.st_mode) and s.st_uid==os.getuid(),'unsafe build receipt')
            text=report.read_text();build=rt.decode(text)
            rt.same((build['status'],build['source_revision'],build['actual_core_tools_built_from'],
                build['core_tree'],build['targets'],build['failures']),
                ('built-current-integrated-Core',CORE,CORE,CORE_TREE,latch.BUILD_TARGETS,[]),'actual build provenance changed')
            rt.same([c['target'] for c in build['commands']],latch.BUILD_TARGETS,'missing completed build target')
            for command in build['commands']:
                require(command['outcome']=='completed' and type(command['returncode']) is int and command['returncode']==0,
                        'actual Core target did not complete')
                rt.same(command['argv'][1:],['build',command['target']],'Core build command/target mismatch')
            self.receipts[report]=(text,[s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,stat.S_IMODE(s.st_mode)])
            self.retain(self.out/'prerequisites/core-build.json',text,role='owner-reviewed-actual-b985-build')
            self.cases=rt.decode(self.inputs[HERE+'adapter-cases.json'])['cases']
            rt.same([c['id'] for c in self.cases],['close-success0','close-success1','close-refusal64','open-refusal64'],
                    'changed immutable raw control inventory')
            self.mapping=rt.decode(self.inputs[HERE+'adapter-fault-mapping.json'])
            self.scripted=[]
            for profile in ('legacy',PROFILE):
                for case in self.cases:
                    transform=(lambda text,controls:self.adapter._legacy.transform_provider(text,controls,family='vloop')) \
                        if profile=='legacy' else self.adapter.transform_provider
                    raw_reader=transform(reader,case['provider']);raw_lease=transform(lease,case['provider'])
                    reader_changes=positive.raw_leaf_projection(reader,raw_reader,self.adapter._legacy)
                    lease_changes=positive.raw_leaf_projection(lease,raw_lease,self.adapter._legacy)
                    commuted,alpha=rename_provider(raw_reader);rt.same(commuted,raw_lease,'alpha/raw replacement does not commute')
                    label=profile+'-'+case['id'];source=self.out/(label+'.vive')
                    self.retain(self.out/'commutation'/(label+'-Reader.vive'),raw_reader,role='unexecuted-Reader-raw-transform')
                    self.retain(source,raw_lease+'\n'+self.inputs[HERE+'adapter-probe.vive.inc'],
                                role='Lease-declaring-module-with-unchanged-raw-probes')
                    item=dict(profile=profile,case=case,path=source,label=label)
                    if case['id']=='close-success1':
                        lines=self.regular(source).splitlines()
                        require(lines[40].startswith('private proc raw_close ') and lines[55].strip()=='fault' and
                            lines[58].strip()=='set data '+('0' if profile=='legacy' else '1'),'frozen exact fault anchors changed')
                        item['fault']=deepcopy(self.mapping['expected_Reference_template'])
                        item['fault']['fault']=item['fault']['fault'].replace('<scripted_source>',str(source))
                    self.scripted.append(item)
                    self.data['alpha_commutations'].append(dict(label=label,Reader_raw_changes=reader_changes,
                        Lease_raw_changes=lease_changes,alpha_changes=alpha,exact_commutation=True))
            self.plan=plan(self,latch);self.data['planned_actors']=self.normalize(self.plan)
            self.data['coverage']=dict(commands=69,native=24,Reference=8,exact_Reference_Faults=2,
                C_builds=6,retirements=6,profile_refusals=7,Core_admissions=10,Core_snapshots=10,
                alpha_commutations=8,Source_clients=0)
            self.save()

        def run(self,spec):
            if spec['kind'] not in ('profile-refusal','fault'):return super().run(spec)
            self.guard('before:'+spec['label'])
            cwd=Path(spec.get('cwd',ROOT))
            argv=list(map(str,spec['argv']));command=dict(label=spec['label'],kind=spec['kind'],argv=argv,
                launcher_argv=[self.tools['python'],str(ROOT/LATCH),'--_exec',*argv],cwd=str(cwd),
                timeout=300,environment=deepcopy(latch.ENV),outcome='attempted')
            if spec['kind']=='fault':command['expected']=deepcopy(spec['expected'])
            self.data['commands'].append(command);self.save()
            try:result=self.h['processes'].run_process(command['launcher_argv'],cwd=cwd,timeout=300,
                env={**os.environ,**latch.ENV})
            except BaseException as error:
                command.update(outcome='exception',message=self.norm(error),stdout=self.norm(getattr(error,'stdout','') or ''),
                    stderr=self.norm(getattr(error,'stderr','') or ''));self.save();raise
            command.update(outcome='completed',returncode=result.returncode,stdout=self.norm(result.stdout),stderr=self.norm(result.stderr))
            self.save();self.guard('after:'+spec['label'])
            if spec['kind']=='profile-refusal':
                require(type(result.returncode) is int and result.returncode!=0 and
                    not result.stdout and 'cost-close-payload-v1 requires only VIVE_OBSERVER_REPORT'
                    in result.stderr,'missing exact profile refusal')
                self.data['macro_refusals'].append(spec['label'])
            else:require(type(result.returncode) is int and result.returncode==0 and not result.stderr,
                         'Reference process failed instead of producing the exact Fault object')
            return result.stdout
    return Receiver


def plan(r,latch):
    specs=[];core=ROOT/'core/.lake/build/bin';tree=r.out/'tree'
    def add(label,kind,argv,**facts):specs.append(dict(label=label,kind=kind,argv=list(map(str,argv)),**facts))
    def snapshot(label,path,**facts):
        add(label+'-admit','admit',[core/'vive','check',path],**facts)
        add(label+'-snapshot','snapshot',[core/'declarations','--snapshot',path],path=str(path),**facts)
    add('cc-version','version',[r.tools['cc'],'--version'])
    add('lean-version','version',[r.tools['lake'],'env','lean','--version'],cwd=str(ROOT/'core'))
    snapshot('Lease-before',r.provider,original=True)
    for mask in (0,2,4,3,5,6,7):
        defines=['-D'+name for bit,name in enumerate(('VIVE_OBSERVER_REPORT','VIVE_OBSERVER_PREHEADER','VIVE_OBSERVER_M1')) if mask&(1<<bit)]
        add('refuse-profile-'+str(mask),'profile-refusal',[r.tools['cc'],'-std=c11','-fsyntax-only',*defines,tree/HERE/'observer.c'])
    for profile,path in (('legacy',OLD+'observer.c'),(PROFILE,HERE+'observer.c')):
        for mode,flags in latch.MODES.items():
            binary=r.out/(profile+'-'+mode+'.bin');label=profile+'-'+mode
            add(label+'-build','build',[r.tools['cc'],'-std=c11','-Wall','-Wextra','-Werror',
                '-DVIVE_OBSERVER_REPORT',*flags,tree/path,tree/HERE/'adapter-probe.c','-o',binary],binary=str(binary))
            for index,case in enumerate(r.cases):
                add(label+'-'+case['id'],'native',[binary,*case['native_argv']],profile=profile,case=case['id'],
                    mode=mode,binary=str(binary),retire=index==len(r.cases)-1)
    for item in r.scripted:
        snapshot(item['label'],item['path'],item=item['label'])
        base=[r.tools['lake'],'env','lean','--run',ROOT/latch.REFERENCE,item['path']]
        add(item['label']+'-Reference','Reference',[*base,'close_probe','-'],cwd=str(ROOT/'core'),item=item['label'])
        if 'fault' in item:add(item['label']+'-fake-close','fault',[*base,'fake_close','-'],
            cwd=str(ROOT/'core'),item=item['label'],expected=deepcopy(item['fault']))
    snapshot('Lease-after',r.provider,original=True)
    require(len(specs)==len({s['label'] for s in specs})==69,'changed bounded raw-gate plan')
    return specs


def execute(r,rt):
    for spec in r.plan:
        r.current_stage=spec['label'];text=r.run(spec);kind=spec['kind']
        item=next((i for i in r.scripted if i['label']==spec.get('item')),None)
        if kind=='snapshot':
            path=spec['path'];value=rt.decode(text)
            rt.same((value['version'],value['entry'],value['sources']),
                (1,path,[[path,r.regular(Path(path))]]),'snapshot not bound to exact declaring module')
            checked_lease(value['interface'],not spec.get('original',False))
        elif kind in ('native','Reference','fault'):
            actual=rt.decode(text)
            expected=(next(c for c in r.cases if c['id']==spec['case'])['expected_native'][spec['profile']]
                if kind=='native' else spec['expected'] if kind=='fault' else item['case']['expected_Reference'][item['profile']])
            rt.same(actual,expected,'raw literal or exact Fault mismatch')
            r.data['observations'].append(dict(label=spec['label'],backend=kind,actual=actual))
            if spec.get('retire'):r.retire(Path(spec['binary']),spec['label'])
        elif kind=='admit':require(text.startswith('checked '),'missing actual Core admission')
        elif kind=='build':
            rt.same(text,'','C build wrote stdout');require(Path(spec['binary']) in r.binary_facts,'owned build identity absent')
        elif kind=='version':require(bool(text.strip()),'empty actual version')
        r.data['validated_stages'].append(spec['label']);r.save()


def main(argv=None):
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('artifacts','source-revision','core-tools-built-from','build-report','lake'):
        parser.add_argument('--'+name,required=True,type=Path if name in ('artifacts','build-report') else str)
    parser.add_argument('--cc',default='clang');args=parser.parse_args(argv)
    require(Path(__file__).resolve()==ROOT/PUBLIC,'review/promote/commit this draft at '+PUBLIC+' before qualification')
    latch=load(ROOT/LATCH,'_fresh_Lease_latch');positive=load(ROOT/POSITIVE,'_fresh_Lease_retirement');rt=positive.rt
    rt.immutable(args.source_revision);rt.immutable(args.core_tools_built_from)
    processes=load(ROOT/latch.PROCESS,'_fresh_Lease_processes')
    tools=dict(python=rt.executable(sys.executable),lake=rt.executable(args.lake),cc=rt.executable(args.cc))
    r=receiver_class(latch,positive)(args,tools,processes);error=None
    try:
        r.guard('initial');r.setup();execute(r,rt)
        rt.same(r.data['validated_stages'],[s['label'] for s in r.plan],'missing validated raw actor')
        require(len(r.data['commands'])==69 and len(r.data['observations'])==34 and
            len(r.data['macro_refusals'])==7 and len(r.data['alpha_commutations'])==8 and
            all(sum(o['backend']==k for o in r.data['observations'])==n
                for k,n in [('native',24),('Reference',8),('fault',2)]),'incomplete raw coverage')
    except BaseException as exc:error=exc;r.fail(exc,getattr(r,'current_stage','setup'))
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
    try:
        require(len(r.data['cleanup'])==6 and r.data['remaining_outputs']==[] and r.data['failures']==[] and
                r.data['first_failure'] is None,
                'unfinished owned raw outputs')
        require(all(c['removed'] is True and c['absent'] is True and c['consumers']==[] for c in r.data['cleanup']),
                'unsafe raw output retirement')
        for row in r.data['files']:
            rt.same(r.norm(r.regular(r.physical(row['path']))),row['text'],'retained raw artifact changed')
        r.data['status']=PASSED;r.save()
    except BaseException as exc:r.fail(exc,'completion');raise
    print(json.dumps(dict(status=PASSED,coverage=r.data['coverage'],
        recovered_allocated_bytes=r.data['recovered_allocated_bytes'])))
    return 0


if __name__=='__main__':raise SystemExit(main())
