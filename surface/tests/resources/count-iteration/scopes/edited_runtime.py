#!/usr/bin/env python3
"""One informed edited-Ok7 history after successful primary/tool qualifications."""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import sys

sys.dont_write_bytecode=True
ROOT=next(p for p in Path(__file__).resolve().parents if (p/'AGENTS.md').is_file() and (p/'surface/vive').is_file())
PACKET='surface/tests/resources/count-iteration/scopes/'
PUBLIC=PACKET+'edited_runtime.py'
TOOLS=PACKET+'normal_tools.py'
CASE=PACKET+'normal-tools/case.json'
PLAN=PACKET+'normal-tools/plan.json'
CODEC=PACKET+'runtime_codecs.py'
ADMISSION=PACKET+'admission.py'
AUDIT=PACKET+'audit.py'
LATCH='surface/tests/count-iteration/latch/runtime.py'
POSITIVE='surface/authoring/count-resource/runtime.py'
ADAPTER_DIR='surface/authoring/count-resource/'
OLD='surface/tests/resources/count-iteration/'
ADAPTER='5d082c9142a4f1dfafbf8233c9741bfcb844e050'
TRANSPORT='d9cefe1b98b08d908433bfe20e99a087be62404a'
PRIMARY='43280c3cd7f2365d56f9e556325044cfa90bf0c2'
PASSED='passed-one-informed-edited-Ok7-Reference-native'


def require(value,message):
    if not value:raise ValueError(message)


def same(a,b,message):
    require(json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False),message)


def load(path,name):
    require(path.resolve()==path and not path.is_symlink(),'redirected helper')
    spec=importlib.util.spec_from_file_location(name,path);require(spec is not None and spec.loader is not None,'missing helper')
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module;spec.loader.exec_module(module)
    require(Path(module.__file__).resolve()==path,'wrong loaded helper origin');return module


def edited_source(template,case):
    require(template.count('@POLICY@')==1,'wrong worker marker count')
    original=template.replace('@POLICY@','keep')
    require(original.count(case['body_before'])==1 and case['caller_body'] in original,'frozen edit anchors changed')
    require(case['body_good']=='{ return Ok(7); }','different informed changed program')
    return original.replace(case['body_before'],case['body_good'],1)


def informed_row(case,codec):
    literal=case['new_informed_client']
    same(literal['expected_Reference'],dict(inputs=literal['inputs'],**literal['expected_public']),'Reference/public literal differs')
    same(literal['expected_public'],dict(ok=True,words=[0,7],fault=None),'changed informed Ok7 literal')
    row=dict(id='informed-tool-edited-Ok7',cohort='one-informed-edited-client',provider_kind='reader',
        inputs=deepcopy(literal['inputs']),provider=deepcopy(literal['provider']),events=deepcopy(literal['events']),keep=['Ok',7])
    raw=codec.native_literal(row,'keep')
    same(raw['outputs_before'],literal['raw_driver_padding']['outputs_before'],'raw sentinel codec changed')
    same(raw['outputs_after'],literal['raw_driver_padding']['outputs_after'],'raw padding/value codec changed')
    for key in ('acquisitions','read_attempts','close_attempts','finalizations','live','physical'):
        same(raw[key],literal[key],'frozen physical literal disagrees with existing codec')
    return row


def primary_header(data,core):
    same([data.get(k) for k in ('format','status','source_revision','actual_core_tools_built_from')],
        ['count-scope-primary-runtime-1','passed-primary39-count-scope-Source-Reference-native',PRIMARY,core],
        'primary receipt is live/failed or has another producing Source/Core')
    require(data.get('first_failure') is None and data.get('failures')==[] and data.get('remaining_outputs')==[],
            'primary failures/outputs remain')


def recount_tools(data,case,tools,original):
    same([data.get(k) for k in ('format','status','runtime_executed','grants_executed')],
        ['R2-normal-tools-1','passed-R2-normal-tools-edited-runtime-pending',False,False],'tool receipt has wrong authority/status')
    require(data.get('first_failure') is None and data.get('failures')==[] and data.get('remaining_outputs')==[],
            'tool receipt is failed or unfinished')
    stages=tools.stages(case)
    same([[c['label'],c['returncode']] for c in data['commands']],stages,'missing/reordered tool actor')
    same(data['planned_stages'],stages,'changed tool protocol');same(data['validated_stages'],[s[0] for s in stages],'unvalidated tool actor')
    edited=original.replace(case['body_before'],case['body_good'],1);contexts={}
    snapshots=data['editor_snapshots'];require(len(snapshots)==len(stages),'missing tool filesystem observations')
    for command,snapshot,(_,code) in zip(data['commands'],snapshots,stages):
        label=command['label'];same(snapshot['label'],label,'filesystem receipt belongs to another tool actor')
        require(command['outcome']=='completed' and type(command['returncode']) is int and
            command['returncode']==code and not (command['stderr'] if code==0 else command['stdout']),
            'tool process failed or changed result channel')
        if label.endswith('-apply-Ok7'):
            key=label.split('-')[0]+'/source.vive';before=deepcopy(snapshot['workspace_before'])
            same(before[key]['text'],original,'tool publication did not start with exact original Source')
            before[key]['text']=edited;same(snapshot['workspace_after'],before,'tool publication changed unrelated workspace/mode')
        else:
            same(snapshot['workspace_before'],snapshot['workspace_after'],'read/refused tool actor published bytes')
            same(snapshot['identity_before'],snapshot['identity_after'],'read/refused tool actor touched Source identity')
        value=json.loads(command['stdout'] if code==0 else command['stderr'])
        if code:
            if '-stale-' in label:tools.refusal(value,'E_STALE',True)
            elif label.endswith('index-write'):tools.refusal(value,'S_CONTROL')
            elif label.endswith('consume-continue') or label.startswith('invalid-emit-'):tools.refusal(value,'S_RESOURCE')
            else:
                routes={'rich-run':'S_UNSUPPORTED','rich-build':'S_UNSUPPORTED','private-api':'S_ENTRY',
                    'provider-free-context':'S_LIBRARY','invalid-expand':'E_ENTRY',
                    'unused-helper-authority':'S_SCOPE','public-resource-boundary':'S_RESOURCE',
                    'matching-retained-finalizer':'S_LIBRARY','pending-profile-boundary':'S_OPERATION'}
                key=next((key for key in routes if label==key or label.startswith(key+'-')),None)
                require(key is not None,'unknown refusal in saved tool protocol');tools.refusal(value,routes[key])
        elif 'api-' in label or label=='replace-api':tools.check_api(value,case,not label.endswith('-False'))
        elif 'context' in label:
            is_replace=label=='replace-context';entry='via_worker' if '-via_worker-' in label else 'scan'
            mode='structured' if is_replace else label.rsplit('-',1)[-1]
            before='context-before' in label or is_replace
            source=original.replace('using keep','using replace') if is_replace else original if before else edited
            if mode!='auto':tools.check_context(value,case,source,entry,not before,mode,'replace' if is_replace else 'keep')
            else:
                prefix=label.removesuffix('auto');a=contexts[prefix+'structured'];b=contexts[prefix+'source']
                size=lambda x:len(json.dumps(x,separators=(',',':'),ensure_ascii=False).encode())
                same(value,b if size(b)<size(a) else a,'saved auto reply changed transport selection')
            contexts[label]=value
        elif label.endswith('-check'):
            same((value['status'],value['profile'],value['core_admission']),('checked','scalar-0','not-run'),'saved Source check overclaimed')
        elif '-inspect' in label:
            failed=label=='unused-helper-authority-inspect'
            same(value['validation'],'surface-check-failed' if failed else 'surface-check-passed','saved inspection authority changed')
            if failed:same(value['diagnostic']['code'],'S_SCOPE','saved recovery diagnostic changed')
            for k in ('profile','experiment','revision_scope','core_admission','boundaries'):
                same(value[k],case['edit_boundary'][k],'saved editor boundary changed')
        elif label.endswith('-apply-Ok7'):
            same((value['status'],value['validation'],value['durability']),('applied','surface-check-passed','fsync-completed'),'saved edit not durably applied')
    same(data['checks'],[dict(engine=e,status='completed-normal-tools') for e in case['primary_engines']],'missing successful tool engine')
    require(len(data['handoffs'])==2,'tool handoff cohort changed')


def receiver_class(latch,positive,admission,codec,tools_module,abi):
    rt=positive.rt;Base=latch.receiver_class(positive)
    class Receiver(Base):
        def __init__(self,args,tools,processes):
            args.phase='one-informed-edited-Ok7';args.fixture_revision=args.case_revision
            super().__init__(args,tools,processes,abi)
            self.declared=[];self.interfaces={};self.external={}
            self.data.update(format='one-informed-edited-Ok7-1',status='running',
                informed_histories=1,primary39_repeated=False,projections=[],payload_products=[],grant_refusals=[],
                external_receipts=[],limits='One informed changed-program follow-through, separate from primary39. '
                'Scripted Reference is not physical FILE evidence. No cost, proof, async/SSH or general resource claim.')
            self.save()

        def fail(self,error,stage):
            super().fail(error,stage);self.data['status']='failed-informed-edited-Ok7';self.save()

        def guard(self,label):
            super().guard(label);same(self.git('status','--porcelain','--',PACKET),'','dirty R2 helper/fixture')

        def receipt(self,path,name):
            """Keep large saved receipts as raw sidecars, never inline them in every checkpoint."""
            path=path.absolute();info=path.lstat()
            require(path.resolve()==path and stat.S_ISREG(info.st_mode) and info.st_uid==os.getuid(),'unsafe receipt/auditor source')
            text=path.read_text();self.receipts[path]=(text,[info.st_dev,info.st_ino,info.st_size,info.st_mtime_ns,stat.S_IMODE(info.st_mode)])
            target=self.out/'prerequisites'/name;target.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
            with target.open('x') as stream:stream.write(text)
            target.chmod(0o644);self.protected[target]=text;self.external[target]=text
            self.data['external_receipts'].append(dict(path=self.norm(target),source=self.norm(path),
                bytes=len(text.encode()),sha256=hashlib.sha256(text.encode()).hexdigest()))
            self.save();return text

        def setup(self):
            same(self.args.core_tools_built_from,admission.CORE_BUILD,'wrong actual Core build')
            same(self.args.core_source_review,self.args.source_revision,'review exact producing Core delta first')
            same(self.git('rev-parse',admission.CORE_BUILD+':core').strip(),admission.CORE_TREE,'wrong actual Core tree')
            delta=self.git('diff','--name-only',admission.CORE_BUILD,self.args.source_revision,'--','core').splitlines()
            same(delta,admission.CORE_DELTA_PATHS,'unreviewed Core source delta')
            for path in delta[2:]:same(self.git('rev-parse',self.args.source_revision+':'+path).strip(),
                self.git('rev-parse',TRANSPORT+':'+path).strip(),'Core host-text fixture changed')
            self.retain(self.out/'reviewed-Core-delta.patch',self.git('diff',admission.CORE_BUILD,self.args.source_revision,'--','core'),role='owner-reviewed-Core-delta')
            for path in (PUBLIC,TOOLS,CODEC,ADMISSION,AUDIT,LATCH,POSITIVE,latch.OLD,latch.PROCESS,latch.REFERENCE,latch.ABI):
                self.bind(self.args.source_revision,path)
            self.case=rt.decode(self.bind(self.args.case_revision,CASE))
            self.retain(self.out/'case.json',json.dumps(self.case,indent=2)+'\n',role='frozen-one-informed-client')
            self.row=informed_row(self.case,codec)
            template=self.bind(self.case['source_revision'],self.case['source_path']);text=edited_source(template,self.case)
            original_provider=self.bind(self.case['provider_revision'],self.case['provider_path'])
            primary=rt.decode(self.receipt(self.args.primary_report,'primary-report.json'));primary_header(primary,admission.CORE_BUILD)
            same(str(self.args.primary_auditor),str(ROOT/AUDIT),'primary auditor must be the canonical Git-controlled public reader')
            self.data['primary_auditor_source']=dict(path=AUDIT,revision=self.args.source_revision,
                producing_primary_pin=PRIMARY,basis='Public canonical auditor bound to producing Git and guarded bytes; historical primary tool identities are record-only.')
            original=template.replace('@POLICY@','keep')
            tools_data=rt.decode(self.receipt(self.args.tools_report,'normal-tools-report.json'));recount_tools(tools_data,self.case,tools_module,original)
            same(tools_data['fixture_revision'],self.args.case_revision,'tool handoff uses another frozen case')
            rt.immutable(tools_data['source_revision'])
            same(self.git('rev-parse',tools_data['source_revision']+':'+TOOLS).strip(),
                self.git('rev-parse',self.args.source_revision+':'+TOOLS).strip(),'tool producer changed since successful receipt')
            for path in ('surface/compiler','surface/tools','surface/vive'):
                current=self.git('rev-parse',self.args.source_revision+':'+path).strip()
                same(tools_data['source_objects'][path],current,'tool qualification predates changed compiler/tools')
                if path!='surface/tools':same(primary['source_objects'][path],current,'primary compiler/CLI changed before edited follow-through')
                self.data['source_objects'][path]=current
            tools_out=ROOT/tools_data['artifacts_relative']
            require(self.args.tools_report.absolute()==tools_out/'report.json','use canonical original successful tool report basis')
            require(self.args.handoff.absolute()==tools_out/'handoff/compiled/manifest.json','select exact compiled tool handoff')
            for engine in ('interpreted','compiled'):
                directory=tools_out/'handoff'/engine
                manifest=rt.decode(self.receipt(directory/'manifest.json',engine+'-manifest.json'))
                same((manifest['source_revision'],manifest['case_revision'],manifest['Source_checked_by_engine']),
                    (tools_data['source_revision'],self.args.case_revision,engine),'handoff producer/engine pin changed')
                same((manifest['source'],manifest['provider']),(str(directory/'source.vive'),str(directory/'provider.vive')),'handoff path substitution')
                same(manifest['literal'],self.case['new_informed_client'],'handoff replaced frozen informed literal')
                require(manifest['runtime_executed'] is False and manifest['grants_executed'] is False,'handoff relabels an old runtime')
                same(self.receipt(directory/'source.vive',engine+'-Source.vive'),text,'handoff is not original worker plus exact Ok7 edit')
                same(self.receipt(directory/'provider.vive',engine+'-provider.vive'),original_provider,'handoff provider changed')
                normalized=rt.decode(json.dumps(manifest).replace(str(tools_out),'$RUN_ROOT').replace(str(ROOT),'$VIVE_ROOT'))
                require(normalized in tools_data['handoffs'],'handoff manifest absent from successful tool receipt')
            build=rt.decode(self.receipt(self.args.build_report,'actual-Core-build.json'));admission.build_provenance(build)
            self.source=self.out/'source.vive';self.provider=self.out/'provider.vive';self.script=self.out/'scripted/provider.vive'
            self.retain(self.source,text,role='exact-informed-Ok7-Source');self.retain(self.provider,original_provider,role='exact-new-declaring-provider')
            for path in (ADAPTER_DIR+'adapters.py',OLD+'reference.py'):self.bind(ADAPTER,path)
            adapter=load(ROOT/ADAPTER_DIR/'adapters.py','_edited_qualified_raw_adapter')
            require(Path(adapter._legacy.__file__).resolve()==ROOT/OLD/'reference.py','wrong legacy raw helper')
            transformed=adapter.transform_provider(original_provider,self.row['provider'])
            self.data['raw_leaf_projection']=positive.raw_leaf_projection(original_provider,transformed,adapter._legacy)
            self.retain(self.script,transformed,role='qualified-raw-leaf-only-script')
            self.transport=self.out/'transport/result.c'
            self.retain(self.transport,self.bind(TRANSPORT,PACKET+'transport/result.c'),role='qualified-direct-Result2-transport')
            self.observer=self.out/'observer-tree'/ADAPTER_DIR/'observer.c'
            for path in (ADAPTER_DIR+'observer.c',OLD+'observer.c'):
                self.retain(self.out/'observer-tree'/path,self.bind(ADAPTER,path),role='qualified-physical-FILE-observer')
            self.units=[dict(id=style,style=style,directory=self.out/'units'/style,
                core=self.out/'units'/style/'generated.vive',reference=self.out/'reference'/style/'client.vive')
                for style in ('inline','shared')]
            self.plan=plan(self,latch,codec);self.data['planned_actors']=self.normalize(self.plan);self.save()

        def run(self,spec):return positive.Qualifier.run(self,spec)
    return Receiver


def plan(r,latch,codec):
    specs=[];core=ROOT/'core/.lake/build/bin'
    def add(label,kind,argv,**facts):specs.append(dict(label=label,kind=kind,argv=list(map(str,argv)),**facts))
    def snapshot(label,path,subject,**facts):
        add(label+'-check','admit',[core/'vive','check',path],**facts)
        add(label+'-snapshot','snapshot',[core/'declarations','--snapshot',path],path=str(path),subject=subject,**facts)
    add('recount-primary','audit',[r.tools['python'],r.args.primary_auditor,'--report',r.args.primary_report,
        '--artifacts',r.args.primary_artifacts,'--origin-root',ROOT])
    add('cc-version','version',[r.tools['cc'],'--version'])
    add('lean-version','version',[r.tools['lake'],'env','lean','--version'],cwd=str(ROOT/'core'))
    snapshot('provider-before',r.provider,'provider');snapshot('script',r.script,'script')
    options=['--core-library',r.provider,'--core-query','compiled','--lake',r.tools['lake']]
    base=[r.tools['python'],ROOT/'surface/vive']
    add('Source-check','Source-check',[*base,'check',r.source,*options])
    for selected in (False,True):add('api-'+str(selected),'api',
        [*base,'api',r.source,*(['--entry','via_worker'] if selected else []),*options],selected=selected)
    for unit in r.units:
        name=unit['id'];directory=unit['directory']
        add(name+'-emit','emit',[*base,'emit-core-export',r.source,'--entry','via_worker','--calls',name,
            '--export-name','surface_export','--output',unit['core'],'--map',directory/'source-map.json',*options],unit=name)
        snapshot(name,unit['core'],'client',unit=name)
        snapshot(name+'-projection',unit['reference'],'projection',unit=name,project=True)
        add(name+'-Reference','Reference',[r.tools['lake'],'env','lean','--run',ROOT/latch.REFERENCE,
            unit['reference'],'surface_export',','.join(map(str,r.row['inputs']))],cwd=str(ROOT/'core'),unit=name)
        export=[core/'nativeC','export',unit['core'],'surface_export','vive_r2_entry']
        for category,path in [('missing',None),('Source-path',r.source),('importing-client',unit['core'])]:
            add(name+'-'+category+'-denied','grant-denial',[*export,*(['--trust-foreign-module',path] if path else [])],unit=name,category=category)
        add(name+'-export','export',[*export,'--trust-foreign-module',r.provider],unit=name)
        for mode,flags in latch.MODES.items():
            binary=directory/(mode+'.bin')
            add(name+'-'+mode+'-build','build',[r.tools['cc'],'-std=c11',*flags,
                '-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types',
                '-DVIVE_OBSERVER_REPORT','-DVIVE_R2_INPUT_WORDS=3','-I',ROOT/'core/runtime',directory/'generated.c',
                r.transport,r.observer,'-o',binary],unit=name,binary=str(binary))
            add(name+'-'+mode+'-native','native',[binary,*codec.native_arguments(r.row)],unit=name,mode=mode,binary=str(binary))
    snapshot('provider-after',r.provider,'provider')
    require(len(specs)==len({s['label'] for s in specs})==44,'changed one-history edited plan');return specs


def execute(r,latch,positive,admission,codec,tools_module,abi):
    rt=positive.rt
    for spec in r.plan:
        r.current_stage=spec['label'];kind=spec['kind'];unit=next((u for u in r.units if u['id']==spec.get('unit')),None)
        if kind=='emit':unit['directory'].mkdir(mode=0o700,parents=True,exist_ok=False)
        if spec.get('project') and kind=='admit':
            text,changes=rt.project_imports(r.regular(unit['core']),str(unit['core']),str(unit['reference']),str(r.provider),str(r.script))
            require(len(changes)==1,'Reference projection changed more than intended provider import')
            r.retain(unit['reference'],text,role='fresh-edited-product-import-only-projection')
            r.data['projections'].append(r.normalize(dict(unit=unit['id'],changes=changes,fresh_Source_product=True)))
        text=r.run(spec)
        if kind=='audit':
            value=rt.decode(text)
            same({k:value[k] for k in ('status','source_revision','actual_Core_build','actors','histories','Reference','native')},
                dict(status='passed-pure-saved-R2-primary-receipt-audit',source_revision=PRIMARY,
                actual_Core_build=admission.CORE_BUILD,actors=1358,histories=39,Reference=156,native=468),
                'saved primary/prerequisite recount did not pass')
            r.data['primary_audit']=value
        elif kind=='Source-check':
            value=rt.decode(text);same((value['status'],value['profile'],value['core_admission']),('checked','scalar-0','not-run'),'wrong fresh Source check boundary')
        elif kind=='api':tools_module.check_api(rt.decode(text),r.case,spec['selected'])
        elif kind=='emit':
            same(text,'','file emission wrote stdout')
            r.retain(unit['core'],role='fresh-informed-Source-product');r.retain(unit['directory']/'source-map.json',role='fresh-authored-map')
            mapping=rt.decode(r.regular(unit['directory']/'source-map.json'))
            require(mapping['source']=='source.vive','map points at another Source')
            r.data['payload_products'].append(dict(unit=unit['id'],facts=codec.payload_guards(r.regular(unit['core']),mapping,False,r.regular(r.source))))
        elif kind=='snapshot':
            value=r.normalize(rt.decode(text));path=r.norm(spec['path'])
            same((value['entry'],value['version'],value['sources']),(path,1,rt.checked_sources(path,r.data['files'])),'snapshot lost exact checked closure')
            if spec['subject'] in ('provider','script'):
                codec.provider_abi(value['interface'],'reader');key='provider'
            else:
                codec.check_core_abi(value['interface'],3)
                abi.check_abi(value['interface'],dict(style=unit['style'],rows=[r.row],outputs=2));key=unit['id']
            if key in r.interfaces:same(value['interface'],r.interfaces[key],'provider/projection checked ABI changed')
            else:r.interfaces[key]=value['interface']
        elif kind=='Reference':
            same(rt.decode(text),r.case['new_informed_client']['expected_Reference'],'edited Reference literal/Fault differs')
            r.data['observations'].append(dict(backend='Reference',unit=unit['id'],actual=rt.decode(text),cohort='informed-edited-Ok7'))
        elif kind=='grant-denial':
            require('requires host trust for declaring module '+repr(r.norm(r.provider)) in r.data['commands'][-1]['stderr'],'wrong declaring-provider denial')
            r.data['grant_refusals'].append(dict(unit=unit['id'],category=spec['category']))
        elif kind=='export':
            codec.check_c_abi(text,3);r.retain(unit['directory']/'generated.c',text,role='actual-Result2-C-export')
        elif kind=='native':
            raw=rt.decode(text);view=codec.check_native(raw,r.row,'keep')
            same(view['words'],r.case['new_informed_client']['expected_public']['words'],'padding became application payload')
            r.data['observations'].append(dict(backend='native',unit=unit['id'],mode=spec['mode'],actual_raw=raw,actual_Result=view,cohort='informed-edited-Ok7'))
            r.retire(Path(spec['binary']),spec['label'])
        elif kind=='admit':require(text.startswith('checked '),'actual Core admission absent')
        elif kind=='build':same(text,'','C compiler wrote stdout');require(Path(spec['binary']) in r.binary_facts,'owned output identity absent')
        elif kind=='version':require(bool(text.strip()),'missing tool version')
        r.data['validated_stages'].append(spec['label']);r.save()


def main(argv=None):
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('artifacts','source-revision','case-revision','core-tools-built-from','core-source-review',
                 'build-report','primary-report','primary-artifacts','tools-report','handoff','lake'):
        parser.add_argument('--'+name,required=True,type=Path if name in
            ('artifacts','build-report','primary-report','primary-artifacts','tools-report','handoff') else str)
    parser.add_argument('--cc',default='clang');args=parser.parse_args(argv)
    args.primary_auditor=ROOT/AUDIT
    require(Path(__file__).resolve()==ROOT/PUBLIC,'promote reviewed edited runtime at '+PUBLIC+' before execution')
    latch=load(ROOT/LATCH,'_edited_latch');positive=load(ROOT/POSITIVE,'_edited_recorder');rt=positive.rt
    admission=load(ROOT/ADMISSION,'_edited_build_metadata');codec=load(ROOT/CODEC,'_edited_pure_codecs')
    tools_module=load(ROOT/TOOLS,'_edited_tool_protocol_only');abi=load(ROOT/latch.ABI,'_edited_abi_codec')
    for value in (args.source_revision,args.case_revision,args.core_tools_built_from,args.core_source_review):rt.immutable(value)
    processes=load(ROOT/latch.PROCESS,'_edited_processes');lake=rt.executable(args.lake)
    tools=dict(python=rt.executable(sys.executable),lake=lake,lean=rt.executable(str(Path(lake).parent/'lean')),cc=rt.executable(args.cc))
    r=receiver_class(latch,positive,admission,codec,tools_module,abi)(args,tools,processes);error=None
    try:
        r.guard('initial');r.setup();execute(r,latch,positive,admission,codec,tools_module,abi)
        same(r.data['validated_stages'],[s['label'] for s in r.plan],'missing/unvalidated edited actor')
        require(len(r.data['commands'])==44 and len(r.data['observations'])==8 and
            sum(o['backend']=='Reference' for o in r.data['observations'])==2 and
            len(r.data['grant_refusals'])==6 and len(r.data['projections'])==2,'incomplete informed cohort')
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
            r.data['first_failure'] is None and all(c['removed'] is True and c['absent'] is True and
            c['consumers']==[] and c['bytes']>0 and c['allocated_bytes']>0 for c in r.data['cleanup']),
            'unfinished/unsafe informed-output retirement')
        for row in r.data['files']:
            same(r.norm(r.regular(r.physical(row['path']))),row['text'],'retained edited artifact changed')
        for row in r.data['external_receipts']:
            raw=r.regular(r.physical(row['path'])).encode()
            same((len(raw),hashlib.sha256(raw).hexdigest()),(row['bytes'],row['sha256']),'raw receipt sidecar changed')
        r.data.update(status=PASSED,coverage=dict(informed_histories=1,commands=44,Reference=2,native=6,
            Source_emissions=2,exports=2,grants_denied=6,C_builds=6,retirements=6,primary39_repeated=False))
        r.save()
    except BaseException as exc:r.fail(exc,'completion');raise
    print(json.dumps(dict(status=PASSED,coverage=r.data['coverage'])));return 0


if __name__=='__main__':raise SystemExit(main())
