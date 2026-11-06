#!/usr/bin/env python3
"""Bounded actual focused-body editor qualification; no runtime/fact collection."""
import argparse
from copy import deepcopy
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import types

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents
            if (p/'AGENTS.md').is_file() and (p/'surface/AGENTS.md').is_file())
HERE = 'surface/tests/context/focused-edits/'
PUBLIC = HERE+'editor.py'
CASES = '6a7f3830568132c2a3f2b62048d32d1a43cfe4a6'
PLAN = '883c45a7edcd1c9130f96296528a78725d10c8a4'
RUNTIME = 'bc47d6de5849b16c0bd3bdfdb6d664113cb440a1'
BUILD = '63560fe1d9c00933ff1e4430c1f282fa4c1f58e6'
CORE_TREE = 'f25b8ddd32e7e835a79a28dd756f4694e100454e'
BUILD_APPROVAL = '41f1130b4f0c2076067a7b797e24324abb668a37'
BUILD_SUMMARY = 'docs/research/results/surface-custody-context/focused-edit-admission-summary.json'
PROCESS = 'surface/tests/cross_layer/processes.py'
EDIT_BOUNDARY = dict(public_editor='unchanged',source='one root body only',
    provider='checked source declarations; no provider operation executed',
    unbound='compiler, foreign implementations, tests and intent',
    publication='single-file replace; noncooperating writers may race final checks')
CONTEXT_BOUNDARY = dict(signatures='not behavior summaries',custody='no flow-sensitive obligation map',
    core_admission='not-run',revision='source bytes only; compiler and libraries unbound')
LIMITS = ('Six informed edits, three frozen invalid bodies, three stale-revision causes only. '
    'Ordinary checkout tools/imports are trusted; no captured-source provenance. '
    'Compiled provider queries include nested locked Lake work, not independently counted processes. '
    'Source-only context and existing Source/provider edit revisions retain their meanings. '
    'Prior products are preserved historical bytes, not fresh edited-workspace client admission. '
    'No captured facts/basis, new edit authority, native replay, static parity, costs or whole-agent claim.')


def need(value,message):
    if not value: raise ValueError(message)


def same(a,b,message):
    def equal(x,y):
        if type(x) is not type(y):return False
        if type(x) is dict:return x.keys()==y.keys() and all(equal(x[k],y[k]) for k in x)
        if type(x) in (list,tuple):return len(x)==len(y) and all(equal(v,w) for v,w in zip(x,y))
        return x==y
    need(equal(a,b),message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def decode(raw,*,floats=False):
    def pairs(items):
        value={}
        for key,item in items:
            need(key not in value,'duplicate JSON key');value[key]=item
        return value
    def number(text):
        value=float(text);need(floats and math.isfinite(value),'unexpected JSON float');return value
    def bad(_):raise ValueError('nonfinite JSON')
    return json.loads(raw,object_pairs_hook=pairs,parse_float=number,parse_constant=bad)


def regular(path):
    s=path.lstat()
    need(path.resolve()==path and stat.S_ISREG(s.st_mode),'noncanonical/nonregular input')
    identity=[s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode,s.st_uid,s.st_nlink]
    raw=path.read_bytes();t=path.lstat()
    same([t.st_dev,t.st_ino,t.st_size,t.st_mtime_ns,t.st_ctime_ns,t.st_mode,t.st_uid,t.st_nlink],identity,'input changed while reading')
    return raw,identity


def elf(path):
    s=path.lstat();need(path.resolve()==path and stat.S_ISREG(s.st_mode) and os.access(path,os.X_OK),'unsafe Core ELF')
    before=[s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode]
    h=hashlib.sha1(b'blob '+str(s.st_size).encode()+b'\0')
    with path.open('rb') as stream:
        need(stream.read(4)==b'\x7fELF','not ELF');stream.seek(0)
        for chunk in iter(lambda:stream.read(1024*1024),b''):h.update(chunk)
    t=path.lstat();same([t.st_dev,t.st_ino,t.st_size,t.st_mtime_ns,t.st_ctime_ns,t.st_mode],before,'ELF changed while hashing')
    return dict(path=str(path),bytes=s.st_size,blob=h.hexdigest(),identity=before)


def edits(lines,changes):
    lines=list(lines)
    for change in changes:
        n=change['line']-1
        need(type(change['line']) is int and 0<=n<53 and lines[n]==change['old'],'wrong numbered edit anchor')
        need('\n' not in change['new'] and '\r' not in change['new'],'edit changes line inventory')
        lines[n]=change['new']
    need(len(lines)==53,'not Source53');return lines


def body(raw,entry):
    # The frozen ordinary Source53 has exact run/relay declaration boundaries.
    lines=raw.decode().splitlines(keepends=True);need(len(lines)==53,'body requires frozen Source53')
    first,last=(10,41) if entry=='run' else (50,52)
    need(lines[first].startswith(('pub ' if entry=='run' else '')+entry+'('),'wrong literal function header')
    need(lines[last]=='}\n','wrong literal closing line')
    start=sum(map(len,lines[:first]))+lines[first].index('{')
    end=sum(map(len,lines[:last+1]))-1
    return raw.decode()[start:end]


def source_text(lines):return ('\n'.join(lines)+'\n').encode()


def revisions(source,provider,path):
    manifest=json.dumps(dict(entry=str(path),sources=[[str(path),provider.decode()]]),
                        sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()
    p=blob(b'vive-core-provider-source-v1\0'+manifest)
    r=blob(b'vive-provider-bound-edit-v1\0'+json.dumps([blob(source),p],separators=(',',':')).encode())
    return r,p


def api_literal(packet,selected):
    p=packet['api_literal'];value=dict(profile=p['profile'],module=p['module'],
        domains={k:v for k,v in p['full_domains'].items() if not selected or k in p['selected_run_domain_keys']},
        functions={k:v for k,v in p['functions'].items() if not selected or k=='run'})
    return dict(value,fingerprint=hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest())


def context_literal(source,packet):
    signatures=dict(run=([['limit','Count']],'Result[Total,Code]',True),
        relay=([['h','Reader','edit']],'Result[Total,Code]',False),
        open_reader=([],'Result[Reader,Code]',False),
        read_reader=([['reader','Reader','edit']],'Result[Byte,Code]',False),
        close_reader=([['reader','Reader','take']],'Result[Done,Code]',False))
    functions={}
    for name,(parameters,result,public) in signatures.items():
        f=dict(parameters=parameters,result=result,public=public,source='source.vive',module_public=public)
        if name in ('run','relay'):
            f['body']=body(source,name)
            f['calls']=(['close_reader','open_reader','read_reader']+
                        (['relay'] if b'match relay(h)' in source else [])) if name=='run' else []
        else:f['body']='Core binding'
        functions[name]=f
    return dict(profile='scalar-0',revision=blob(source),validation='surface-check-passed',module='custody_context',
        entry='run',domains=packet['api_literal']['full_domains'],sums={},
        resources=dict(Reader=dict(trap_finalizer='close_reader')),functions=functions,callers=[],
        omitted_functions=1,boundaries=CONTEXT_BOUNDARY)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision','lake','runtime-report-blob'):parser.add_argument('--'+name,required=True)
    for name in ('output','build-report','runtime-report','runtime-root'):parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--runtime-origin-root',type=Path,default=ROOT)
    args=parser.parse_args();out=args.output.absolute()
    need(out.resolve()==out and out.is_relative_to(ROOT/'.local') and not out.exists(),'fresh canonical ignored task required')
    out.mkdir(mode=0o700)
    report=dict(format='focused-edited-editor/1',status='running',source_revision=args.source_revision,
        runtime_revision=RUNTIME,fixture_revision=CASES,plan_revision=PLAN,Core_build=BUILD,core_tree=CORE_TREE,
        python_optimize=sys.flags.optimize,limits=LIMITS,actors=[],git_reads=[],guards=[],files=[],
        workspace_transitions=[],completed=[],first_failure=None,runtime_observations=0,captured_facts=0)
    protected={};work_state={};tool_state={};current='setup'
    def save():
        temporary=out/'report.next.json';need(not temporary.exists() and not temporary.is_symlink(),'report collision')
        with temporary.open('x') as stream:
            json.dump(report,stream,sort_keys=True,separators=(',',':'),allow_nan=False);stream.write('\n');stream.flush();os.fsync(stream.fileno())
        temporary.replace(out/'report.json')
    def retain(path,raw,*,mode=0o644,work=False):
        need(path.is_relative_to(out) and path!=out,'artifact escaped task')
        path.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        with path.open('xb') as stream:stream.write(raw)
        path.chmod(mode);actual,identity=regular(path);need(actual==raw,'write/readback differs')
        (work_state if work else protected)[path]=(raw,identity)
        report['files'].append(dict(path=str(path),bytes=len(raw),blob=blob(raw),mode=oct(mode)))
        return path
    def git(*argv):
        need(argv[0] in ('show','rev-parse','status','check-ignore'),'non-read-only Git command')
        done=subprocess.run(['git',*argv],cwd=ROOT,capture_output=True,timeout=60)
        report['git_reads'].append(dict(argv=['git',*argv],returncode=done.returncode));save()
        need(done.returncode==0 and not done.stderr,'Git source read failed');return done.stdout
    def frozen(pin,path,expected=None):
        raw=git('show',pin+':'+path)
        if expected is not None:same(blob(raw),expected,'wrong frozen input object')
        retain(out/'inputs'/pin/path,raw);return raw
    def inventory():
        actual={};directories=set()
        for p in (out/'work').rglob('*'):
            need(p.resolve()==p and not p.is_symlink(),'redirected workspace member')
            if p.is_dir():directories.add(p);continue
            raw,identity=regular(p);need(identity[-1]==1 and identity[-2]==os.getuid(),'unsafe owned workspace file')
            actual[str(p)]=dict(identity=identity,blob=blob(raw),bytes=len(raw))
        expected_dirs=set()
        for p in work_state:
            for parent in p.parents:
                if parent==out/'work':break
                need(parent.is_relative_to(out/'work'),'workspace escaped task');expected_dirs.add(parent)
        need(directories==expected_dirs,'workspace directory inventory changed')
        return actual
    def guard(label):
        same(git('rev-parse','HEAD').decode().strip(),args.source_revision,'HEAD changed')
        same(git('status','--porcelain','--untracked-files=normal'),b'','dirty Source')
        same(git('rev-parse','HEAD:core').decode().strip(),CORE_TREE,'Core changed')
        for path,(raw,identity) in protected.items():
            actual,now=regular(path);same(now,identity,'protected identity changed');need(actual==raw,'protected bytes changed')
        same(inventory(),{str(p):dict(identity=i,blob=blob(raw),bytes=len(raw)) for p,(raw,i) in work_state.items()},'workspace bytes/identity/mode/inventory changed')
        for p,expected in tool_state.items():
            s=p.stat();same([s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode],expected,'tool changed')
        report['guards'].append(label);save()
    save()
    try:
        need(Path(__file__).resolve()==ROOT/PUBLIC,'promote/commit reviewed receiver first')
        need(sys.flags.optimize in (0,1),'normal/-O only')
        for pin in (args.source_revision,args.runtime_report_blob):need(re.fullmatch('[0-9a-f]{40}',pin),'full source/report object identities required')
        same(git('check-ignore',str(out.relative_to(ROOT))).strip(),str(out.relative_to(ROOT)).encode(),'output is not ignored')
        own=frozen(args.source_revision,PUBLIC);need(own==Path(__file__).read_bytes(),'executing receiver differs from committed source')
        paths=[PROCESS,'surface/vive','surface/tools/edit_command.py','surface/tools/edit.py','surface/tools/resource_edit.py',
               'surface/tools/provider_snapshot.py','surface/tools/context.py']
        for path in paths:
            raw=frozen(args.source_revision,path);need(regular(ROOT/path)[0]==raw,'checkout helper differs from producing source')
            protected[ROOT/path]=(raw,regular(ROOT/path)[1])
        for p in ('surface/__init__.py','surface/tools/__init__.py'):
            need(not (ROOT/p).exists() and not (ROOT/p).is_symlink(),'unreviewed namespace initializer')
        report['source_objects']={p:git('rev-parse',args.source_revision+':'+p).decode().strip() for p in ('core','surface/compiler','surface/tools','surface/vive')}
        raw=regular(args.build_report.absolute())[0];build=decode(raw,floats=True);retain(out/'build.json',raw)
        approved=decode(frozen(BUILD_APPROVAL,BUILD_SUMMARY))['Core_build']
        same([build[k] for k in ('status','revision','core_tree','exit_code','targets')],['passed',BUILD,CORE_TREE,0,['vive','declarations','nativeC']],'wrong fresh build')
        same(build['command'],approved['command'],'different coherent build command')
        same(build['tool_artifacts'],approved['tool_artifacts'],'build differs from independently frozen actual ELF objects')
        same(args.lake,build['command'][0],'Lake differs from actual fresh build')
        tools=dict(python=str(Path(sys.executable).absolute()),lake=args.lake)
        for name,row in zip(('vive','declarations','nativeC'),build['tool_artifacts']):
            path=ROOT/'core/.lake/build/bin'/name;same(elf(path),row,'Core artifact differs from approved build')
        for path in [*map(Path,tools.values()),*(ROOT/'core/.lake/build/bin'/n for n in ('vive','declarations','nativeC'))]:
            s=path.stat();need(stat.S_ISREG(s.st_mode) and os.access(path,os.X_OK),'unsafe executable')
            tool_state[path]=[s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode]
        report['tools']=tools;report['actual_ELF_artifacts']=build['tool_artifacts']
        raw,info=regular(args.runtime_report.absolute());same(blob(raw),args.runtime_report_blob,'runtime receipt differs from trusted launch approval')
        runtime=decode(raw,floats=True);retain(out/'runtime-prerequisite.json',raw)
        same([runtime[k] for k in ('source_revision','status','first_failure','failures','remaining_outputs')],
            [RUNTIME,'passed-focused-edited19-Source-Core-Reference-native',None,[],[]],'runtime prerequisite incomplete')
        same([len(runtime[k]) for k in ('commands','validated_stages','cleanup','observations')],[1064,1064,108,456],'runtime prerequisite wrong bounded coverage')
        same([runtime[k] for k in ('core_tree','actual_core_tools_built_from','fixture_revision')],[CORE_TREE,BUILD,CASES],'runtime provenance differs')
        report['runtime_prerequisite']=dict(path=str(args.runtime_report.absolute()),blob=args.runtime_report_blob,
            original_output=runtime['artifacts_relative'],mode=runtime['python_optimize'],identity=info,
            trust='Root-approved exact completed receipt; full independent offline audit is a prerequisite, not rerun here.')
        runtime_root=args.runtime_root.absolute();need(runtime_root.resolve()==runtime_root,'canonical restored runtime tree required')
        origin=args.runtime_origin_root.absolute();need(origin.is_absolute() and '..' not in origin.parts,'canonical original runtime checkout basis required')
        original_output=origin/runtime['artifacts_relative']
        need(original_output.is_relative_to(origin/'.local') and '..' not in original_output.parts,'unsafe original runtime output basis')
        report['runtime_prerequisite'].update(restored_root=str(runtime_root),original_checkout=str(origin))
        old={row['path']:row for row in runtime['files']};need(len(old)==len(runtime['files']),'duplicate runtime retained file')
        def prior(label):
            need(label.startswith('$RUN_ROOT/') and '..' not in Path(label).parts,'unsafe prior artifact label')
            path=runtime_root/label.removeprefix('$RUN_ROOT/');raw,identity=regular(path)
            if label in old:
                same(old[label]['mode'],'0644','unexpected qualified prior product mode')
                same(stat.S_IMODE(identity[5]),0o644,'restored prior product mode changed')
                text=raw.decode('utf-8').replace(str(original_output),'$RUN_ROOT').replace(str(origin),'$VIVE_ROOT')
                same(text,old[label]['text'],'restored prior product bytes differ from approved report')
            return raw
        packet=decode(frozen(CASES,HERE+'cases.json','1fa1e9faa0b865c57f7440c22649c31ccf6c75df'))
        plan=decode(frozen(PLAN,HERE+'runtime-plan.json','b71ccebf646f106a0620b2b718078277cf99dc12'))
        p=packet['seed'];seed=decode(frozen(p['git'],p['path'],p['blob']))['fixtures']['client.vive']
        p=packet['provider'];provider=frozen(p['git'],p['path'],p['blob'])
        frozen_units={(r['case'],r['edition']):r for r in plan['Source_units']}
        command_by_label={r['label']:r for r in runtime['commands']};workspaces={};cases=[];copied=[]
        for case in packet['cases']:
            before=source_text(edits(seed,case['prepare']));after=source_text(edits(edits(seed,case['prepare']),case['after']))
            for edition,raw in [('before',before),('after',after)]:
                row=frozen_units[(case['id'],edition)];same([len(raw),blob(raw)],[row['bytes'],row['blob']],'materialization differs from frozen plan')
                retain(out/'materialized'/case['id']/(edition+'.vive'),raw)
            entry=case['entry_to_edit'];old_body=body(before,entry);new_body=body(after,entry)
            start=before.decode().index(old_body);need(before.count(old_body.encode())==1,'body transport not unique')
            need((before.decode()[:start]+new_body+before.decode()[start+len(old_body):]).encode()==after,'whole-body splice differs from frozen after')
            directory=out/'work'/case['id'];source=retain(directory/'source.vive',before,mode=0o640,work=True)
            declared=retain(directory/'provider.vive',provider,work=True)
            good=retain(directory/'good.txt',new_body.encode(),work=True)
            item=dict(case=case['id'],entry=entry,directory=directory,source=source,provider=declared,
                      before=before,after=after,good=good,before_body=old_body,after_body=new_body)
            if 'bad' in case:
                invalid=source_text(edits(edits(seed,case['prepare']),[case['bad']]))
                item['bad']=retain(directory/'bad.txt',body(invalid,entry).encode(),work=True);item['diagnostic']=case['bad']['expect_code']
            for style in ('inline','shared'):
                for suffix,label in [('core.vive','$RUN_ROOT/units/'+case['id']+'/before/'+style+'/generated.vive'),
                    ('map.json','$RUN_ROOT/native/'+case['id']+'-before-'+style+'/map.json'),
                    ('native.c','$RUN_ROOT/native/'+case['id']+'-before-'+style+'/generated.c')]:
                    need(label in old,'missing qualified baseline product');raw=prior(label)
                    path=retain(directory/'prior'/(style+'-'+suffix),raw,work=True)
                    copied.append(dict(source=label,path=str(path),bytes=len(raw),blob=blob(raw)))
            for selected in (False,True):
                c=command_by_label[case['id']+'-before-api-'+str(selected)];saved=c['raw_streams']['stdout'];raw=prior(saved['path'])
                same([len(raw),blob(raw)],[saved['bytes'],saved['blob']],'prior API physical stream differs')
                same(decode(raw),api_literal(packet,selected),'prior API differs from independent literal')
                path=retain(directory/'prior'/('api-'+str(selected)+'.json'),raw,work=True)
                copied.append(dict(source=saved['path'],path=str(path),bytes=len(raw),blob=blob(raw)))
            label='$RUN_ROOT/Core/'+case['id']+'/before.vive';need(label in old,'missing handwritten Core baseline')
            raw=prior(label);path=retain(directory/'prior'/'handwritten.vive',raw,work=True)
            copied.append(dict(source=label,path=str(path),bytes=len(raw),blob=blob(raw)))
            cases.append(item);workspaces[item['case']]=item
        need(len(cases)==6 and len(copied)==54,'wrong six-editor/prior-product scope');report['prior_products']=copied
        for key,original in [('stale-helper',cases[0]),('stale-provider',cases[2])]:
            directory=out/'work'/key
            item=dict(original,case=key,directory=directory,
                source=retain(directory/'source.vive',original['after'],mode=0o640,work=True),
                provider=retain(directory/'provider.vive',provider,work=True),
                good=retain(directory/'good.txt',original['after_body'].encode(),work=True),
                before=original['after'],after=original['after'])
            if key=='stale-helper':
                lines=item['after'].decode().splitlines();need(lines[51]=='  return Ok(0);','wrong frozen private-helper stale anchor')
                lines[51]='  return Ok(1);';item['mutated_source']=source_text(lines)
            else:item['mutated_provider']=provider+b'\n# focused-editor provider freshness; declarations unchanged\n'
            workspaces[key]=item
        process=types.ModuleType('_focused_editor_process');process.__file__='git:'+args.source_revision+':'+PROCESS
        exec(compile(git('show',args.source_revision+':'+PROCESS),process.__file__,'exec',dont_inherit=True,optimize=sys.flags.optimize),process.__dict__)
        env=dict(PATH=str(Path(args.lake).parent)+':/usr/bin:/bin',LANG='C.UTF-8',LC_ALL='C.UTF-8',TZ='UTC',PYTHONDONTWRITEBYTECODE='1')
        py=[tools['python'],'-B',*(['-O'] if sys.flags.optimize else [])];steps=[]
        def add(label,kind,item,source,provider_bytes,*,apply=None,token=None,publication=None,code=0,diagnostic=None,selected=False):
            options=['--core-library',str(item['provider']),'--lake',args.lake,'--core-query','compiled']
            if kind in ('inspect','apply'):
                argv=[*py,str(ROOT/'surface/vive'),'edit',kind,str(item['source']),'--entry',item['entry']]
                if kind=='apply':argv+=['--expect',token,'--body-file',str(apply)]
            elif kind=='api':argv=[*py,str(ROOT/'surface/vive'),'api',str(item['source']),*(['--entry','run'] if selected else [])]
            else:argv=[*py,str(ROOT/'surface/tools/context.py'),str(item['source']),'--entry','run','--dependencies','--expand','relay','--format','structured']
            steps.append(dict(label=label,kind=kind,workspace=item['case'],argv=[*argv,*options],cwd=str(ROOT),timeout=300,
                environment=env,expected_exit=code,expected_source_blob=blob(source),expected_provider_blob=blob(provider_bytes),
                publication_blob=blob(publication) if publication is not None else None,diagnostic=diagnostic,selected=selected))
        for item in cases:
            case=item['case'];before=item['before'];after=item['after'];token=revisions(before,provider,item['provider'])[0]
            add(case+'-inspect-before','inspect',item,before,provider)
            for selected in (False,True):add(case+'-api-before-'+str(selected),'api',item,before,provider,selected=selected)
            add(case+'-context-before','context',item,before,provider)
            if 'bad' in item:
                add(case+'-bad','apply',item,before,provider,apply=item['bad'],token=token,code=2,diagnostic=item['diagnostic'])
                add(case+'-inspect-refused','inspect',item,before,provider)
            add(case+'-apply','apply',item,before,provider,apply=item['good'],token=token,publication=after)
            add(case+'-inspect-after','inspect',item,after,provider)
            for selected in (False,True):add(case+'-api-after-'+str(selected),'api',item,after,provider,selected=selected)
            add(case+'-context-after','context',item,after,provider)
        item=cases[0];token=revisions(item['before'],provider,item['provider'])[0]
        add('stale-pre-edit','apply',item,item['after'],provider,apply=item['good'],token=token,code=2,diagnostic='E_STALE')
        add('stale-pre-edit-inspect','inspect',item,item['after'],provider)
        for key in ('stale-helper','stale-provider'):
            item=workspaces[key];initial=item['after'];token=revisions(initial,provider,item['provider'])[0]
            add(key+'-inspect-before','inspect',item,initial,provider);add(key+'-context-before','context',item,initial,provider)
            changed=item.get('mutated_source',initial);pbytes=item.get('mutated_provider',provider)
            steps.append(dict(label=key+'-mutation',kind='mutation',workspace=key,
                              path=str(item['source'] if key=='stale-helper' else item['provider']),blob=blob(changed if key=='stale-helper' else pbytes)))
            add(key+'-apply','apply',item,changed,pbytes,apply=item['good'],token=token,code=2,diagnostic='E_STALE')
            add(key+'-inspect-after','inspect',item,changed,pbytes);add(key+'-context-after','context',item,changed,pbytes)
            add(key+'-api-after','api',item,changed,pbytes)
        same([len(steps),sum(s['kind']!='mutation' for s in steps)],[76,74],'changed bounded actor plan')
        report.update(planned_steps=steps,planned_actors=74,host_mutations=2,environment=env,
                      coverage=dict(accepted_edits=6,invalid_preservations=3,stale_preservations=3,prior_product_copies=54,
                                    inspect=20,apply=12,api=26,context=16))
        guard('all-inputs-bodies-revisions-products-and-76steps-fixed-before-targets')
        for spec in steps:
            current=spec['label'];item=workspaces[spec['workspace']];guard('before:'+current)
            before=inventory();source=work_state[item['source']][0];pbytes=work_state[item['provider']][0]
            if spec['kind']=='mutation':
                path=Path(spec['path']);raw=item.get('mutated_source') if path==item['source'] else item.get('mutated_provider')
                same(blob(raw),spec['blob'],'wrong planned host mutation');path.write_bytes(raw)
                actual,identity=regular(path);need(actual==raw,'mutation readback differs');work_state[path]=(raw,identity)
                report['workspace_transitions'].append(dict(label=current,kind='trusted-causal-mutation',before=before,after=inventory()))
                guard('after:'+current);report['completed'].append(current);save();continue
            same([blob(source),blob(pbytes)],[spec['expected_source_blob'],spec['expected_provider_blob']],'wrong planned entry state')
            actor=dict(spec,outcome='attempted');report['actors'].append(actor);save()
            try:done=process.run_process(spec['argv'],cwd=ROOT,timeout=spec['timeout'],env=env,binary=True)
            except BaseException as error:
                actor['outcome']=type(error).__name__
                for channel in ('stdout','stderr'):retain(out/'streams'/current/(channel+'.bin'),getattr(error,channel,b'') or b'')
                save();raise
            actor.update(outcome='completed',returncode=done.returncode)
            for channel,raw in [('stdout',done.stdout),('stderr',done.stderr)]:
                path=retain(out/'streams'/current/(channel+'.bin'),raw);actor[channel]=dict(path=str(path),bytes=len(raw),blob=blob(raw))
            save();need(type(done.returncode) is int and done.returncode==spec['expected_exit'],'wrong target exit/category')
            need(not (done.stderr if done.returncode==0 else done.stdout),'wrong target output channel')
            value=decode(done.stdout if done.returncode==0 else done.stderr)
            if spec['publication_blob'] is not None:
                raw,identity=regular(item['source']);need(raw==item['after'] and blob(raw)==spec['publication_blob'],'published bytes differ from exact frozen after')
                same(stat.S_IMODE(identity[5]),0o640,'accepted edit changed mode');need(identity[-1]==1 and identity[-2]==os.getuid(),'unsafe publication')
                work_state[item['source']]=(raw,identity);source=raw
            guard('after:'+current)
            if spec['expected_exit']:
                same(value['status'],'rejected','refusal became tool error')
                if spec['diagnostic']=='E_STALE':same(value,dict(status='rejected',code='E_STALE',message='Surface or Core source changed; inspect again'),'wrong stale cause')
                else:
                    same(set(value),{'status','diagnostic'},'unexpected bad-edit authority')
                    d=value['diagnostic'];same(d['code'],spec['diagnostic'],'wrong frozen bad-body diagnosis')
                    need({'code','message','line','column'}<=set(d)<={'code','message','line','column','source'} and
                         type(d['message']) is str and bool(d['message']) and all(type(d[k]) is int and d[k]>0 for k in ('line','column')),'wrong diagnostic record')
                same(inventory(),before,'rejected edit changed physical workspace')
            elif spec['kind'] in ('inspect','apply'):
                expected_revision,provider_revision=revisions(source,pbytes,item['provider'])
                expected=dict(profile='scalar-0',experiment='provider-bound-edit-v1',revision_scope='surface-source-graph-and-core-provider-closure',
                    provider_revision=provider_revision,core_admission='not-run',boundaries=EDIT_BOUNDARY,
                    validation='surface-check-passed',revision=expected_revision)
                if spec['kind']=='inspect':expected.update(entry=item['entry'],body=body(source,item['entry']))
                else:expected.update(status='applied',durability='fsync-completed')
                same(value,expected,'exact editor contract/revision/body/durability differs')
            elif spec['kind']=='api':same(value,api_literal(packet,spec['selected']),'full/selected API changed')
            else:same(value,context_literal(source,packet),'structured body/dependency/Source-only context changed')
            actor['validated']=True;report['workspace_transitions'].append(dict(label=current,kind=spec['kind'],before=before,after=inventory()))
            report['completed'].append(current);save()
        same(report['completed'],[s['label'] for s in steps],'missing/reordered planned step')
        same(len(report['actors']),74,'missing actual actor');need(all(a.get('validated') is True for a in report['actors']),'partial actual actor')
        for item in cases:need(work_state[item['source']][0]==item['after'],'final main source is not frozen after')
        for name,row in zip(('vive','declarations','nativeC'),build['tool_artifacts']):same(elf(ROOT/'core/.lake/build/bin'/name),row,'final Core artifact changed')
        guard('final');report['status']='passed-focused-six-editor-transactions-only';save()
        print(report['status']);return 0
    except BaseException as error:
        report.update(status='failed-focused-editor',first_failure=dict(stage=current,type=type(error).__name__,message=str(error)))
        try:guard('failure-final')
        except BaseException as final_error:report['final_guard_error']=dict(type=type(final_error).__name__,message=str(final_error))
        save();raise


if __name__=='__main__':raise SystemExit(main())
