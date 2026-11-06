#!/usr/bin/env python3
"""Bounded R2 normal-tool gate; edited-client runtime/grants are a Root handoff."""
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
PUBLIC=PACKET+'normal_tools.py'
CASE=PACKET+'normal-tools/case.json'
PLAN=PACKET+'normal-tools/plan.json'
R1='surface/tests/resources/count-iteration/normal_tools.py'
LATCH='surface/tests/count-iteration/latch/runtime.py'
POSITIVE='surface/authoring/count-resource/runtime.py'
ADMISSION=PACKET+'admission.py'
PASSED='passed-R2-normal-tools-edited-runtime-pending'
FAILED='failed-R2-normal-tools'


def require(value,message):
    if not value:raise ValueError(message)


def same(actual,expected,message):
    require(json.dumps(actual,sort_keys=True,allow_nan=False)==json.dumps(expected,sort_keys=True,allow_nan=False),message)


def load(path,name):
    require(path.resolve()==path and not path.is_symlink(),'redirected helper')
    spec=importlib.util.spec_from_file_location(name,path)
    require(spec is not None and spec.loader is not None,'missing helper loader')
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module;spec.loader.exec_module(module)
    require(Path(module.__file__).resolve()==path,'loaded helper origin changed')
    return module


def blob(text):
    raw=text.encode();return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def api_literal(case,selected):
    record=case['api_literal'];value={k:deepcopy(record[k]) for k in ('profile','module','functions')}
    value['domains']=deepcopy(record['selected_domains' if selected else 'full_domains'])
    return dict(value,fingerprint=hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest())


def check_api(value,case,selected):same(value,api_literal(case,selected),'API/fingerprint differs from independent literal')


def check_context(value,case,source,entry,edited,mode,policy='keep'):
    expected=case['context_literal'];same({k:value[k] for k in ('profile','module','validation')},
        {k:expected[k] for k in ('profile','module','validation')},'context identity/validation changed')
    same(value['entry'],entry,'wrong selected context');same(value['revision'],blob(source),'context revision is not Source-only blob')
    same(value['boundaries'],expected['boundaries'],'context claims different custody/revision/Core authority')
    for k,v in expected['normal_scope_authority'].items():same(value[k],v,'context lost normal public scope authority')
    if mode=='source':
        same((value['format'],value['files']),('source',{'source.vive':source}),'source context lost authored bytes');return
    key=entry if entry=='via_worker' else 'scan_after' if edited else 'scan_before'
    same(sorted(value['functions']),expected['functions'][key],'wrong selected callable closure')
    for field in ('resources','sums'):same(value[field],expected[field],'context type/terminal facts changed')
    same(value['callers'],expected['callers'][entry],'context callers changed')
    same(value['omitted_functions'],expected['omitted_functions'][key],'context omission count changed')
    same(value['domains'],{k:case['api_literal']['full_domains'][k] for k in expected['domain_keys'][key]},'context domains changed')
    for name,record in value['functions'].items():
        for field,literal in case['signatures'][name].items():same(record[field],literal,'context signature changed')
        body=(case['caller_body'].replace('using keep','using '+policy) if entry=='via_worker' else
              case['body_good'] if edited else case['body_before']) if name==entry else (
              'Core binding' if name in ('open_reader','read_reader','close_reader') else 'omitted; use --expand '+name)
        same(record['body'],body,'context replaced authored body or exposed an unrequested body')
        if name==entry:same(record['calls'],expected['calls'][key],'selected calls changed')


def refusal(value,code,stale=False):
    same(value['status'],'rejected','tool error is not semantic refusal')
    same(value['code'] if stale else value.get('diagnostic',{}).get('code',value.get('code')),code,'wrong refusal route')


def stages(case):
    """Finite order/codes from the frozen tool protocol, before any actor launches."""
    result=[]
    def add(label,code=0):result.append([label,code])
    def contexts(prefix):
        for entry,mode in [('via_worker','structured'),('scan','structured'),('scan','source'),('scan','auto')]:
            add(prefix+'-'+entry+'-'+mode)
    for engine in case['primary_engines']:
        p=engine+'-';add(p+'check')
        for selected in (False,True):add(p+'api-before-'+str(selected))
        contexts(p+'context-before');add(p+'inspect-before');add(p+'provider-before')
        for bad in case['bad_bodies']:add(p+bad['id'],2)
        for label in ('inspect-after-refusals','apply-Ok7','inspect-Ok7'):add(p+label)
        for selected in (False,True):add(p+'api-after-'+str(selected))
        contexts(p+'context-after');add(p+'stale-pre-edit',2);add(p+'stale-Source',2)
        add(p+'inspect-Source-comment');add(p+'stale-provider',2)
        add(p+'inspect-provider-comment');add(p+'api-provider-comment')
        contexts(p+'context-provider-comment');add(p+'provider-commented')
        if engine=='compiled':
            add(p+'stale-retarget',2);add(p+'inspect-retarget');contexts(p+'context-retarget')
        add(p+'inspect-restored')
    for label in ('replace-check','replace-api','replace-context','replace-inspect'):add(label)
    for label in ('rich-run','rich-build','private-api','provider-free-context','invalid-expand',
                  'invalid-emit-inline','invalid-emit-shared'):add(label,2)
    for label in ('unused-helper-authority','public-resource-boundary','matching-retained-finalizer','pending-profile-boundary'):
        add(label+'-check',2);add(label+'-context',2)
        if label=='unused-helper-authority':add(label+'-inspect')
    require(len(result)==len({s[0] for s in result})==90,'changed bounded tool stage inventory')
    return result


def receiver_class(latch,positive,r1,admission):
    rt=positive.rt;Base=latch.receiver_class(positive)
    class Receiver(Base):
        def __init__(self,args,tools,processes):
            args.phase='R2-normal-tools';args.fixture_revision=args.case_revision
            super().__init__(args,tools,processes,None)
            self.work=self.out/'work';self.work_state=None;self.forbidden=[];self.declared=[]
            self.data.update(format='R2-normal-tools-1',status='running',mutations=[],editor_snapshots=[],
                checks=[],handoffs=[],runtime_executed=False,grants_executed=False,counts_executed=False,
                limits='Normal Source tools and one informed Ok7 edit only. Source context is not provider-bound '
                'and has no flow-sensitive custody map. Edited-client runtime/grants remain a separate Root gate.')
            self.save()

        def guard(self,label):
            super().guard(label)
            same(self.git('status','--porcelain','--',PACKET,R1),'','dirty tool dependency')
            if self.work_state is not None:same(r1.tree(self.work),self.work_state,'unexpected mutable workspace change')

        def fail(self,error,stage):
            super().fail(error,stage);self.data['status']=FAILED
            if self.work.exists():
                try:self.data['failure_workspace']=r1.tree(self.work)
                except BaseException as exc:self.data['failure_workspace_error']=self.norm(exc)
            self.save()

        def setup(self):
            same(self.args.core_tools_built_from,admission.CORE_BUILD,'wrong actual Core build')
            same(self.args.core_source_review,self.args.source_revision,'review exact producing Core delta first')
            same(self.git('rev-parse',admission.CORE_BUILD+':core').strip(),admission.CORE_TREE,'actual build tree changed')
            delta=self.git('diff','--name-only',admission.CORE_BUILD,self.args.source_revision,'--','core').splitlines()
            same(delta,admission.CORE_DELTA_PATHS,'Core differs beyond reviewed docs/test delta')
            for path in delta[2:]:same(self.git('rev-parse',self.args.source_revision+':'+path).strip(),
                self.git('rev-parse',admission.CORE_DELTA_REVIEW+':'+path).strip(),'Core host-text regression changed')
            self.retain(self.out/'reviewed-Core-delta.patch',self.git('diff',admission.CORE_BUILD,self.args.source_revision,'--','core'),role='explicit-owner-reviewed-Core-delta')
            helpers=[PUBLIC,R1,LATCH,POSITIVE,ADMISSION,latch.OLD,latch.PROCESS,
                'surface/tools/context.py','surface/tools/edit.py','surface/tools/edit_command.py',
                'surface/tools/resource_edit.py','surface/tools/provider_snapshot.py']
            for path in helpers:self.bind(self.args.source_revision,path)
            self.data['helper_inventory']=helpers
            for path in ('core','surface/compiler','surface/tools','surface/vive'):
                self.data['source_objects'][path]=self.git('rev-parse',self.args.source_revision+':'+path).strip()
            raw=self.bind(self.args.case_revision,CASE);self.case=rt.decode(raw)
            self.retain(self.out/'inputs/case.json',raw,role='frozen-informed-tool-case')
            self.retain(self.out/'inputs/plan.json',self.bind(self.args.case_revision,PLAN),role='frozen-tool-plan')
            self.planned=stages(self.case);self.data['planned_stages']=deepcopy(self.planned)
            c=self.case;self.original=self.bind(c['source_revision'],c['source_path']).replace('@POLICY@','keep')
            self.provider_original=self.bind(c['provider_revision'],c['provider_path'])
            require(self.original.count(c['body_before'])==1 and c['caller_body'] in self.original,'frozen body anchors changed')
            buildpath=self.args.build_report.absolute();info=buildpath.lstat()
            require(buildpath.resolve()==buildpath and stat.S_ISREG(info.st_mode) and info.st_uid==os.getuid(),'unsafe build receipt')
            text=buildpath.read_text();admission.build_provenance(rt.decode(text))
            self.receipts[buildpath]=(text,[info.st_dev,info.st_ino,info.st_size,info.st_mtime_ns,stat.S_IMODE(info.st_mode)])
            self.retain(self.out/'prerequisites/Core-build.json',text,role='reviewed-actual-b985-build')
            self.work.mkdir(mode=0o700)
            self.units={}
            for name,policy in [('interpreted','keep'),('compiled','keep'),('replace','replace')]:
                directory=self.work/name;directory.mkdir(mode=0o700)
                source=directory/'source.vive';provider=directory/'provider.vive';alternate=directory/'provider-alt.vive'
                source.write_text(self.original.replace('using keep','using '+policy));source.chmod(0o640)
                for p in (provider,alternate):p.write_text(self.provider_original);p.chmod(0o644)
                self.units[name]=dict(source=source,provider=provider,alternate=alternate,policy=policy)
            bodies={'good':c['body_good'],'stale':c['body_stale'],**{b['id']:b['body'] for b in c['bad_bodies']}}
            for name,body in bodies.items():(self.work/(name+'.body')).write_text(body)
            self.invalid=self.work/'invalid.vive';self.invalid.write_text(self.original.replace(c['body_before'],c['bad_bodies'][1]['body'],1))
            self.forbidden=[self.work/'forbidden.bin',self.work/'invalid-inline.vive',self.work/'invalid-inline.json',
                self.work/'invalid-shared.vive',self.work/'invalid-shared.json']
            self.negatives=[]
            frozen_plan=rt.decode((self.out/'inputs/plan.json').read_text())
            for row in frozen_plan['matching_profile_controls']:
                src=self.bind(self.args.case_revision,row['source'])
                if row['policy']:src=src.replace('@POLICY@',row['policy'])
                directory=self.work/row['id'];directory.mkdir(mode=0o700);source=directory/'source.vive';source.write_text(src)
                provider=self.units['compiled']['provider']
                if row['provider']!='Reader':
                    provider=directory/'provider.vive';provider.write_text(self.bind(self.args.case_revision,row['provider']))
                self.negatives.append(dict(row,source_path=source,provider_path=provider))
            self.work_state=r1.tree(self.work);self.initial_work=deepcopy(self.work_state)
            self.data['initial_workspace']=deepcopy(self.work_state);self.save()

        def mutation(self,label,path,text):
            self.guard('before-mutation:'+label);before=deepcopy(self.work_state)
            key=path.relative_to(self.work).as_posix();require(key in before and before[key]['kind']=='file','unknown controlled mutation')
            expected=deepcopy(before);expected[key]['text']=text;path.write_text(text)
            same(r1.tree(self.work),expected,'mutation touched unrelated bytes/mode/inventory')
            self.work_state=expected;self.data['mutations'].append(dict(label=label,path=self.norm(path),before=before,after=deepcopy(expected)))
            self.guard('after-mutation:'+label)

        def options(self,engine,provider):return ['--core-library',provider,'--core-query',engine,'--lake',self.tools['lake']]

        def run_tool(self,label,argv,source,code=0,publication=None,binary=None):
            self.current_stage=label;self.guard('before:'+label)
            same([label,code],self.planned[len(self.data['commands'])],'undeclared/reordered tool stage')
            before=deepcopy(self.work_state);old=r1.identity(source)
            row=dict(label=label,argv=list(map(str,argv)),cwd=str(ROOT),timeout=300,outcome='attempted',expected_returncode=code)
            row['launcher_argv']=[self.tools['python'],str(ROOT/LATCH),'--_exec',*row['argv']]
            self.declared.append([label,code]);self.data['commands'].append(row)
            if binary is not None:
                require(not binary.exists() and not binary.is_symlink(),'preexisting forbidden binary');self.owned.append(binary)
            self.save()
            try:result=self.h['processes'].run_process(row['launcher_argv'],cwd=ROOT,timeout=300,env={**os.environ,**latch.ENV})
            except BaseException as error:
                row.update(outcome='exception',message=self.norm(error),stdout=self.norm(getattr(error,'stdout','') or ''),stderr=self.norm(getattr(error,'stderr','') or ''));self.save();raise
            finally:
                if binary is not None and (binary.exists() or binary.is_symlink()):self.binary_facts[binary]=self.binary_identity(binary)
            row.update(outcome='completed',returncode=result.returncode,stdout=self.norm(result.stdout),stderr=self.norm(result.stderr));self.save()
            require(type(result.returncode) is int and result.returncode==code and not (result.stderr if code==0 else result.stdout),
                    'wrong process outcome/channel: '+label)
            require('Traceback (most recent call last)' not in result.stderr,'traceback is not a semantic refusal')
            value=rt.decode(result.stdout if code==0 else result.stderr)
            if publication is not None:
                expected=deepcopy(before);expected[source.relative_to(self.work).as_posix()]['text']=publication
                same(r1.tree(self.work),expected,'publication changed more than selected source body/mode')
                self.work_state=expected
            else:same(r1.identity(source),old,'read/refused command touched Source identity')
            self.guard('after:'+label)
            require(not any(p.exists() or p.is_symlink() for p in self.forbidden),'invalid/unsupported tool published a product')
            self.data['editor_snapshots'].append(dict(label=label,identity_before=old,identity_after=r1.identity(source),
                workspace_before=before,workspace_after=deepcopy(self.work_state)))
            self.data['validated_stages'].append(label);self.save();return value

        def inspect_tool(self,label,engine,source,provider,body,entry='scan',failure=None):
            value=self.run_tool(label,[self.tools['python'],ROOT/'surface/vive','edit','inspect',source,'--entry',entry,*self.options(engine,provider)],source)
            for key,literal in self.case['edit_boundary'].items():
                if key in ('profile','experiment','revision_scope','core_admission','boundaries'):same(value[key],literal,'edit boundary changed')
            same(value['entry'],entry,'wrong editor selection');same(value['body'],body,'inspect expanded/replaced authored body')
            same(value['validation'],'surface-check-failed' if failure else 'surface-check-passed','wrong inspection authority')
            if failure:same(value['diagnostic']['code'],failure,'wrong recovery diagnostic')
            for key in ('revision','provider_revision'):rt.immutable(value[key])
            require('context' not in value,'normal inspect unexpectedly includes context');return value

        def api_tool(self,label,engine,source,provider,selected):
            argv=[self.tools['python'],ROOT/'surface/vive','api',source,*(['--entry','via_worker'] if selected else []),*self.options(engine,provider)]
            value=self.run_tool(label,argv,source);check_api(value,self.case,selected);return value

        def contexts(self,label,engine,source,provider,edited,policy='keep'):
            replies={}
            for entry,mode in [('via_worker','structured'),('scan','structured'),('scan','source'),('scan','auto')]:
                value=self.run_tool(label+'-'+entry+'-'+mode,[self.tools['python'],ROOT/'surface/tools/context.py',source,
                    '--entry',entry,'--format',mode,*self.options(engine,provider)],source)
                if mode!='auto':check_context(value,self.case,source.read_text(),entry,edited,mode,policy)
                replies[entry+'-'+mode]=value
            structured=replies['scan-structured'];full=replies['scan-source']
            size=lambda value:len(json.dumps(value,separators=(',',':'),ensure_ascii=False).encode())
            same(replies['scan-auto'],full if size(full)<size(structured) else structured,'auto did not use documented UTF8 heuristic')
            return replies

        def snapshot(self,label,source,provider):
            value=self.run_tool(label,[ROOT/'core/.lake/build/bin/declarations','--snapshot',provider],source)
            same((value['version'],value['entry'],value['sources']),(1,str(provider),[[str(provider),provider.read_text()]]),'provider snapshot not source-bound');return value

        def apply_tool(self,label,engine,source,provider,expect,body,code=0,publication=None):
            value=self.run_tool(label,[self.tools['python'],ROOT/'surface/vive','edit','apply',source,'--entry','scan',
                '--expect',expect,'--body-file',self.work/(body+'.body'),*self.options(engine,provider)],source,code,publication)
            if code==0:
                same((value['status'],value['validation'],value['durability']),('applied','surface-check-passed','fsync-completed'),'publication was not durably applied')
                for key in ('profile','experiment','revision_scope','core_admission','boundaries'):
                    same(value[key],self.case['edit_boundary'][key],'apply boundary changed')
            return value
    return Receiver


def workflow(r):
    c=r.case;python=r.tools['python'];surface=[python,ROOT/'surface/vive'];common=None;published=None
    for engine in c['primary_engines']:
        unit=r.units[engine];source,provider=unit['source'],unit['provider'];prefix=engine+'-'
        value=r.run_tool(prefix+'check',list(surface)+['check',source,*r.options(engine,provider)],source)
        same((value['status'],value['profile'],value['core_admission']),('checked','scalar-0','not-run'),'Source check boundary changed')
        for selected in (False,True):r.api_tool(prefix+'api-before-'+str(selected),engine,source,provider,selected)
        before_context=r.contexts(prefix+'context-before',engine,source,provider,False)
        before=r.inspect_tool(prefix+'inspect-before',engine,source,provider,c['body_before'])
        original_provider=r.snapshot(prefix+'provider-before',source,provider)
        for bad in c['bad_bodies']:
            refusal(r.apply_tool(prefix+bad['id'],engine,source,provider,before['revision'],bad['id'],2),bad['code'])
        same(r.inspect_tool(prefix+'inspect-after-refusals',engine,source,provider,c['body_before']),before,'invalid edit changed inspection')
        published=r.original.replace(c['body_before'],c['body_good'],1)
        applied=r.apply_tool(prefix+'apply-Ok7',engine,source,provider,before['revision'],'good',publication=published)
        after=r.inspect_tool(prefix+'inspect-Ok7',engine,source,provider,c['body_good'])
        same(after['revision'],applied['revision'],'apply/inspect disagree');same(after['provider_revision'],before['provider_revision'],'body edit changed provider revision')
        same(applied['provider_revision'],before['provider_revision'],'apply changed provider scope');require(after['revision']!=before['revision'],'body edit left old token valid')
        for selected in (False,True):r.api_tool(prefix+'api-after-'+str(selected),engine,source,provider,selected)
        after_context=r.contexts(prefix+'context-after',engine,source,provider,True)
        require(after_context['scan-structured']['revision']!=before_context['scan-structured']['revision'],'context missed private body edit')
        if common is not None:same(source.read_text(),common,'engines published different Source bytes')
        common=source.read_text()
        handoff=r.out/'handoff'/engine
        r.retain(handoff/'source.vive',source.read_text(),role='informed-edited-Ok7-Source-runtime-pending')
        r.retain(handoff/'provider.vive',provider.read_text(),role='exact-declaring-provider-runtime-pending')
        record=dict(source_revision=r.args.source_revision,case_revision=r.args.case_revision,
            source=str(handoff/'source.vive'),provider=str(handoff/'provider.vive'),literal=c['new_informed_client'],
            runtime_executed=False,grants_executed=False,Source_checked_by_engine=engine)
        r.retain(handoff/'manifest.json',json.dumps(record,indent=2)+'\n',role='exact-edited-client-handoff')
        r.data['handoffs'].append(r.normalize(record))
        refusal(r.apply_tool(prefix+'stale-pre-edit',engine,source,provider,before['revision'],'stale',2),'E_STALE',True)
        r.mutation(prefix+'outside-Source-comment',source,published+c['source_comment'])
        refusal(r.apply_tool(prefix+'stale-Source',engine,source,provider,after['revision'],'stale',2),'E_STALE',True)
        changed=r.inspect_tool(prefix+'inspect-Source-comment',engine,source,provider,c['body_good'])
        require(changed['revision']!=after['revision'],'Source comment missed edit token');same(changed['provider_revision'],before['provider_revision'],'Source comment changed provider scope')
        r.mutation(prefix+'restore-Source',source,published)
        r.mutation(prefix+'provider-comment',provider,r.provider_original+c['provider_comment'])
        refusal(r.apply_tool(prefix+'stale-provider',engine,source,provider,after['revision'],'stale',2),'E_STALE',True)
        changed=r.inspect_tool(prefix+'inspect-provider-comment',engine,source,provider,c['body_good'])
        require(changed['revision']!=after['revision'] and changed['provider_revision']!=after['provider_revision'],'provider bytes missed edit scope')
        r.api_tool(prefix+'api-provider-comment',engine,source,provider,True)
        same(r.contexts(prefix+'context-provider-comment',engine,source,provider,True),after_context,'provider-only change contaminated Source-only context')
        commented=r.snapshot(prefix+'provider-commented',source,provider)
        same(commented['interface'],original_provider['interface'],'comment changed provider interface');require(commented['sources']!=original_provider['sources'],'snapshot omitted provider comment')
        r.mutation(prefix+'restore-provider',provider,r.provider_original)
        if engine=='compiled':
            alternate=unit['alternate']
            refusal(r.apply_tool(prefix+'stale-retarget',engine,source,alternate,after['revision'],'stale',2),'E_STALE',True)
            changed=r.inspect_tool(prefix+'inspect-retarget',engine,source,alternate,c['body_good'])
            require(changed['provider_revision']!=after['provider_revision'] and changed['revision']!=after['revision'],'same-byte canonical provider path ignored')
            same(r.contexts(prefix+'context-retarget',engine,source,alternate,True),after_context,'retarget changed Source-only context')
        r.mutation(prefix+'restore-original',source,r.original)
        same(r.inspect_tool(prefix+'inspect-restored',engine,source,provider,c['body_before']),before,'restored Source/provider token changed')
        r.data['checks'].append(dict(engine=engine,status='completed-normal-tools'));r.save()
    unit=r.units['replace'];source,provider=unit['source'],unit['provider'];engine='compiled'
    value=r.run_tool('replace-check',list(surface)+['check',source,*r.options(engine,provider)],source)
    same((value['status'],value['profile'],value['core_admission']),('checked','scalar-0','not-run'),'replace canary check boundary changed')
    r.api_tool('replace-api',engine,source,provider,True)
    value=r.run_tool('replace-context',[python,ROOT/'surface/tools/context.py',source,'--entry','scan','--format','structured',*r.options(engine,provider)],source)
    check_context(value,c,source.read_text(),'scan',False,'structured','replace')
    r.inspect_tool('replace-inspect',engine,source,provider,c['body_before'])
    source=r.units['compiled']['source'];provider=r.units['compiled']['provider'];options=r.options(engine,provider)
    for label,argv,code,binary in [
        ('rich-run',list(surface)+['run',source,'--entry','via_worker','--inputs','[3,0,0]',*options],'S_UNSUPPORTED',None),
        ('rich-build',list(surface)+['build',source,'--entry','via_worker','--inputs','[3,0,0]','--output',r.work/'forbidden.bin',*options],'S_UNSUPPORTED',r.work/'forbidden.bin'),
        ('private-api',list(surface)+['api',source,'--entry','scan',*options],'S_ENTRY',None),
        ('provider-free-context',[python,ROOT/'surface/tools/context.py',source,'--entry','via_worker'],'S_LIBRARY',None),
        ('invalid-expand',[python,ROOT/'surface/tools/context.py',source,'--entry','via_worker','--format','source','--expand','absent',*options],'E_ENTRY',None)]:
        refusal(r.run_tool(label,argv,source,2,binary=binary),code)
    for style in ('inline','shared'):
        refusal(r.run_tool('invalid-emit-'+style,list(surface)+['emit-core-export',r.invalid,'--entry','via_worker','--calls',style,
            '--output',r.work/('invalid-'+style+'.vive'),'--map',r.work/('invalid-'+style+'.json'),*options],r.invalid,2),'S_RESOURCE')
    for row in r.negatives:
        source,provider=row['source_path'],row['provider_path'];options=r.options(engine,provider)
        refusal(r.run_tool(row['id']+'-check',list(surface)+['check',source,*options],source,2),row['code'])
        refusal(r.run_tool(row['id']+'-context',[python,ROOT/'surface/tools/context.py',source,'--entry','run','--format','source',*options],source,2),row['code'])
        if row['id']=='unused-helper-authority':
            r.inspect_tool(row['id']+'-inspect',engine,source,provider,'{\n  return Ok(0);\n}',entry='run',failure=row['code'])


def main(argv=None):
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('artifacts','source-revision','core-tools-built-from','core-source-review','build-report','lake'):
        parser.add_argument('--'+name,required=True,type=Path if name in ('artifacts','build-report') else str)
    parser.add_argument('--case-revision');args=parser.parse_args(argv);args.case_revision=args.case_revision or args.source_revision
    require(Path(__file__).resolve()==ROOT/PUBLIC,'promote reviewed receiver/case/plan before running '+PUBLIC)
    latch=load(ROOT/LATCH,'_R2_tools_latch');positive=load(ROOT/POSITIVE,'_R2_tools_recorder');rt=positive.rt
    r1=load(ROOT/R1,'_R2_tools_workspace_only');admission=load(ROOT/ADMISSION,'_R2_tools_build_metadata')
    for value in (args.source_revision,args.case_revision,args.core_source_review,args.core_tools_built_from):rt.immutable(value)
    processes=load(ROOT/latch.PROCESS,'_R2_tools_processes');lake=rt.executable(args.lake)
    tools=dict(python=rt.executable(sys.executable),lake=lake,lean=rt.executable(str(Path(lake).parent/'lean')))
    r=receiver_class(latch,positive,r1,admission)(args,tools,processes);error=None
    try:
        r.guard('initial');r.setup();workflow(r)
        same(r1.tree(r.work),r.initial_work,'completed tool workflow did not restore exact workspace')
        same([[c['label'],c['returncode']] for c in r.data['commands']],r.declared,'missing/reordered tool actor')
        same(r.declared,r.planned,'declared protocol was not fully executed')
        same(r.data['validated_stages'],[c['label'] for c in r.data['commands']],'unvalidated tool actor')
        same(r.data['checks'],[dict(engine=e,status='completed-normal-tools') for e in r.case['primary_engines']],'missing engine workflow')
        require(len(r.data['handoffs'])==2 and r.data['failures']==[] and r.data['first_failure'] is None,'incomplete tool handoff')
    except BaseException as exc:error=exc;r.fail(exc,getattr(r,'current_stage','setup'))
    finally:
        for binary in r.owned:
            if binary.exists() or binary.is_symlink():
                try:r.retire(binary,'unexpected-forbidden-output-finalization')
                except BaseException as exc:
                    if error is None:error=exc
                    r.fail(exc,'retirement')
        r.data['remaining_outputs']=[r.norm(p) for p in r.owned if p.exists() or p.is_symlink()]
        try:r.guard('final')
        except BaseException as exc:
            if error is None:error=exc
            r.fail(exc,'final-guard')
        r.data['recovered_allocated_bytes']=sum(c['allocated_bytes'] for c in r.data['cleanup']);r.save()
    if error is not None:raise error
    r.data['status']=PASSED;r.data['coverage']=dict(commands=len(r.data['commands']),query_engines=2,
        replace_canaries=1,edited_informed_histories=1,runtime_observations=0,grants=0)
    r.save();print(json.dumps(dict(status=PASSED,coverage=r.data['coverage'],handoff='handoff/compiled/manifest.json')));return 0


if __name__=='__main__':raise SystemExit(main())
