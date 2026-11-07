#!/usr/bin/env python3
"""Offline normal02 reader. Immutable Git/data reads only; no target replay.

--artifacts may select a standard-restored normal-02 directory. Original path
basis remains separate; absent files never fall back to the original run tree.
"""
import argparse
import ast
from collections import Counter
from copy import deepcopy
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import posixpath
import re
import stat
import subprocess
import sys
from types import SimpleNamespace

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE='surface/tests/pattern-scope-composition/'
PRODUCER='7c1d1be3e7996fb9ebea55b6db1873443bb6e89f'
FIXTURE='bae5e3e6db2268b8f00e66564a53c9bc45af5815'
BUILD='ab2abe19561b66705c342876053edaedc9932f82'
APPROVAL='e4d45d7ebb4b3acfb9e98a5c4489e60598555f0e'
REVIEW='b7a3354aebef603656f089b7cb5e6a0e9583885e'
REVIEW_BLOB='7cb5e487b4299cde9963ac7f06bd3a6d0d7db4ad'
ADAPTER='5d082c9142a4f1dfafbf8233c9741bfcb844e050'
TRANSPORT='d9cefe1b98b08d908433bfe20e99a087be62404a'
OLD='surface/tests/resources/count-iteration/'
ADIR='surface/authoring/count-resource/'
SCOPES=OLD+'scopes/'
RUN_REL='.local/object-model-research/pattern-scope-replay-normal-02'
HELPERS=[ADIR+'runtime.py','surface/tests/count-iteration/latch/runtime.py',
    'surface/tests/cross_layer/processes.py',OLD+'contract.py',SCOPES+'runtime_codecs.py',
    'surface/tests/context/focused-edits/runtime.py',SCOPES+'runtime_prerequisites.py',SCOPES+'transport/check.py']
MODES={'O0':['-O0'],'O2':['-O2']}
_GIT={}


def need(value,message):
    if not value:raise ValueError(message)


def same(a,b,message):
    def equal(x,y):
        if type(x) is not type(y):return False
        if isinstance(x,dict):return x.keys()==y.keys() and all(equal(x[k],y[k]) for k in x)
        if isinstance(x,(list,tuple)):return len(x)==len(y) and all(equal(v,w) for v,w in zip(x,y))
        return x==y
    need(equal(a,b),message)


def decode(raw,floats=False):
    def pairs(rows):
        value={}
        for k,v in rows:need(k not in value,'duplicate JSON key');value[k]=v
        return value
    def bad(v):raise ValueError('unexpected JSON number: '+v)
    def floating(v):
        n=float(v);need(floats and math.isfinite(n),'unexpected/nonfinite JSON float');return n
    return json.loads(raw,object_pairs_hook=pairs,parse_float=floating,parse_constant=bad)


def canonical(v):return json.dumps(v,sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False)
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def git(*args):
    need(args[0] in ('show','rev-parse','ls-tree','diff'),'non-source Git operation')
    if args not in _GIT:
        p=subprocess.run(['git',*args],cwd=ROOT,capture_output=True,timeout=60)
        need(p.returncode==0 and not p.stderr,'immutable Git read failed');_GIT[args]=p.stdout.decode()
    return _GIT[args]


def frozen(pin,path):return git('show',pin+':'+path)


def pure(pin,path,names,namespace):
    """Only explicitly reviewed pure functions; no producer/compiler imports."""
    nodes=ast.parse(frozen(pin,path)).body;selected=[]
    for name in names:
        found=[n for n in nodes if isinstance(n,ast.FunctionDef) and n.name==name]
        need(len(found)==1,'missing pure helper');selected.extend(found)
    exec(compile(ast.Module(body=selected,type_ignores=[]),'git:'+pin+':'+path,'exec'),namespace)
    return SimpleNamespace(**namespace)


def helpers():
    codec=pure(PRODUCER,SCOPES+'runtime_codecs.py',
        ['result_literal','reference_literal','lease_events','native_literal','native_arguments','check_c_abi'],
        dict(require=need,canonical=canonical,deepcopy=deepcopy,re=re))
    imports=pure(PRODUCER,OLD+'runtime.py',['project_imports'],dict(require=need,same=same,posixpath=posixpath))
    signatures=next(ast.literal_eval(n.value) for n in ast.parse(frozen(ADAPTER,OLD+'reference.py')).body
        if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='SIGNATURES' for t in n.targets))
    tape=pure(PRODUCER,ADIR+'negative/audit.py',['scripted_provider'],dict(require=need,SIGNATURES=signatures))
    return codec,imports,tape


def groups(packet):
    """Independent literal unpacking; never read producer unit.rows as authority."""
    same([r['id'].split('-')[0] for r in packet['cases']],['C%02d'%i for i in range(1,21)],'frozen20 identity')
    result={}
    for c in packet['cases']:
        if 'entry' not in c:continue
        for i,h in enumerate(c.get('histories',[c]),1):
            e=h['expected']
            for policy in ['keep','replace']:
                if policy not in e:continue
                if 'source' in c:paths=[(c['source'],'candidate')]
                elif 'sources' in c:paths=[(c['sources'][policy],'candidate')]
                else:paths=[(packet['sources'][policy],'candidate'),(packet['sources']['match_controls'][policy],'match')]
                for path,treatment in paths:
                    key=(path,c.get('provider_profile','reader'),c['entry'],policy,treatment)
                    row=dict(id=c['id']+'/'+str(i),inputs=deepcopy(h['inputs']),provider_kind='reader',
                        provider={**packet['provider']['default_controls'],**h['control_changes']},
                        result=deepcopy(e[policy]),events=deepcopy(e['events']),
                        custody=dict(zip(packet['custody_order'],e['custody'])))
                    result.setdefault(key,[]).append(row)
    need(len(result)==13 and sum(map(len,result.values()))==51,'independent grouping')
    return [dict(source=k[0],profile=k[1],entry=k[2],policy=k[3],treatment=k[4],rows=v) for k,v in result.items()]


class Audit:
    def __init__(self,out,origin):
        self.out=out.resolve();need(out.absolute()==self.out and self.out.is_dir(),'redirected evidence root')
        self.origin=str(origin);self.original_run=self.origin+'/'+RUN_REL
        self.r=decode(self.read('report.json'));self.expected_files=set();self.streams=set();self.labels=[]
        self.git_expected=Counter();self.guards=[dict(phase='initial',untracked='full')]
        self.observations=[];self.units=[];self.admissions=[];self.cleanup=[]
        self.codec,self.imports,self.tape=helpers()
        self.files={x['path']:x for x in self.r['files']};need(len(self.files)==len(self.r['files']),'duplicate file record')
        self.commands=self.r['commands'];self.position=0
        self.tools=dict(python='$VIVE_ROOT/.venv/bin/python',lake='$VIVE_ROOT/.local/spec-tools/lean-4.19.0-linux/bin/lake',
            lean='$VIVE_ROOT/.local/spec-tools/lean-4.19.0-linux/bin/lean',cc='/usr/sbin/clang')
        same(self.r['tools'],self.tools,'tool selection')
        self.env=self.r['selected_environment']
        need(set(self.env)<=set(['PATH','HOME','LANG','LD_LIBRARY_PATH','TMPDIR','LC_ALL','TZ','PYTHONDONTWRITEBYTECODE']),
             'unexpected selected environment')
        same({k:self.env[k] for k in ('PATH','LC_ALL','TZ','PYTHONDONTWRITEBYTECODE')},
             dict(PATH=posixpath.dirname(self.tools['lake'])+':/usr/sbin:/usr/bin:/bin',LC_ALL='C.UTF-8',TZ='UTC',PYTHONDONTWRITEBYTECODE='1'),
             'runtime environment')
        need(all(type(v) is str for v in self.env.values()),'environment scalar type')

    def norm(self,value):return str(value).replace(self.original_run,'$RUN_ROOT').replace(self.origin,'$VIVE_ROOT')
    def norm_data(self,value):return decode(self.norm(json.dumps(value,allow_nan=False)),floats=True)
    def read(self,relative):
        need(type(relative) is str and relative and posixpath.normpath(relative)==relative and
             not relative.startswith('/') and '..' not in PurePosixPath(relative).parts,'unsafe artifact path')
        path=self.out/relative;s=path.lstat()
        need(path.resolve()==path and stat.S_ISREG(s.st_mode),'redirected/missing retained file')
        return path.read_bytes()

    def artifact(self,path,expected=None,role=None):
        need(path.startswith('$RUN_ROOT/'),'artifact outside selected restored root')
        self.expected_files.add(path);raw=self.read(path[len('$RUN_ROOT/'):]);row=self.files.get(path)
        need(row is not None,'missing retained file record: '+path)
        same(row['mode'],'0644','artifact mode receipt');same(self.norm(raw.decode()),row['text'],'retained bytes/record mismatch: '+path)
        same(stat.S_IMODE((self.out/path[len('$RUN_ROOT/'):]).stat().st_mode),0o644,'retained mode')
        if expected is not None:same(self.norm(raw.decode()),expected,'frozen/materialized artifact differs: '+path)
        if role is not None:same(row['role'],role,'artifact role')
        return self.norm(raw.decode())

    def g(self,*args):self.git_expected[args]+=1;return git(*args)
    def bind(self,pin,path):
        text=self.g('show',pin+':'+path);identity=self.g('rev-parse',pin+':'+path).strip()
        return dict(path=path,revision=pin,blob=identity,text=self.norm(text))
    def input(self,pin,path):
        text=self.g('show',pin+':'+path)
        self.artifact('$RUN_ROOT/inputs/'+pin+'/'+path,self.norm(text),'Git-frozen-input');return text

    def actor(self,label,argv,kind='success',timeout=180,native=False):
        need(self.position<len(self.commands),'missing actor: '+label)
        row=self.commands[self.position];self.position+=1;self.labels.append(label)
        same({k:row[k] for k in ('label','argv','cwd','environment','timeout','outcome','validated','launcher_argv')},
            dict(label=label,argv=list(map(str,argv)),cwd='$VIVE_ROOT/core',environment=self.env,timeout=timeout,
                 outcome='completed',validated=True,launcher_argv=[self.tools['python'],'-B','$VIVE_ROOT/'+HERE+'replay.py','--_exec',*map(str,argv)]),
            'actor identity/flag: '+label)
        status='source-boundary-sampled' if native else 'full'
        self.guards.extend([dict(phase='before:'+label,untracked=status),dict(phase='after:'+label,untracked=status)])
        values=[]
        for name in ('stdout','stderr'):
            info=row[name];path='$RUN_ROOT/streams/'+label+'/'+name+'.bin';same(info['path'],path,'stream path')
            raw=self.read(path[len('$RUN_ROOT/'):]);same([info['bytes'],info['blob']],[len(raw),blob(raw)],'raw stream digest: '+label)
            self.streams.add(path);values.append(self.norm(raw.decode('utf-8')))
        stdout,stderr=values
        same(row['returncode'],2 if kind=='refusal' else 1 if kind=='denial' else 0,'actor exit: '+label)
        if kind=='success':same(stderr,'','actor stderr: '+label)
        else:need(not stdout and stderr,'refusal streams: '+label)
        if kind=='denial':need('requires host trust' in stderr,'wrong declaring-provider denial')
        return stderr if kind=='refusal' else stdout

    def core_check(self,path,label):
        text=self.actor(label,['$VIVE_ROOT/core/.lake/build/bin/vive','check',path])
        need(text.startswith('checked ') and text.endswith('\n'),'actual Core check output: '+label)

    def snapshot(self,path,label,closure):
        value=decode(self.actor(label,['$VIVE_ROOT/core/.lake/build/bin/declarations','--snapshot',path]))
        same(sorted(value),['entry','interface','sources','version'],'snapshot fields')
        same({k:value[k] for k in ('entry','sources','version')},dict(entry=path,sources=closure,version=1),'complete closure: '+label)
        saved=self.artifact('$RUN_ROOT/snapshots/'+label+'.json',role='full-actual-Core-snapshot')
        same(decode(saved),value,'saved/raw snapshot disagreement')
        return value['interface']

    def source(self,action,path,profile,label,entry=None,style=None,output=None,word=None,variant=False,refusal=False):
        p=self.providers[profile]
        argv=[self.tools['python'],'-B','$VIVE_ROOT/'+HERE+'replay.py','--_source',action,path,p['root'],p['snapshot']]
        selected_word=word if word is not None else profile=='word_group'
        if selected_word:argv.append('--word')
        if variant:argv.append('--variant')
        for flag,value in [('--entry',entry),('--style',style),('--output',output)]:
            if value is not None:argv.extend([flag,value])
        return decode(self.actor(label,argv,'refusal' if refusal else 'success'))

    def check_literal(self,profile):
        return dict(status='checked',ownership_validated=True,profile='scalar-0',core_admission='not-run',
                    experimental_word_outcomes=profile=='word_group',functions=7 if profile=='migration' else 8 if profile=='word_group' else 10)

    def api(self,g):
        if g['profile']=='word_group':
            module='pattern_scope_word';domains=dict(A=[0,10],Code=[0,63],Input=[0,9],Mode=[0,1]);params=[['n','Input'],['mode','Mode']];result=['A','Code']
        elif g['source'].startswith('sources/modules/'):
            module='entry';domains={'choices.Code':[0,63],'choices.Total':[0,255]};params=[['flag','Bool']];result=['choices.Total','choices.Code']
        else:module='pattern_scope_reader';domains=dict(Code=[0,63],Total=[0,255]);params=[['flag','Bool']];result=['Total','Code']
        value=dict(profile='scalar-0',module=module,domains=domains,functions={g['entry']:dict(parameters=params,result={'Result':result})})
        return dict(value,fingerprint=hashlib.sha256(canonical(value).encode()).hexdigest())

    def product(self,interface,profile,arity,style):
        same(sorted(interface),['nominals','procedures'],'product interface fields')
        provider=self.providers[profile]['interface'];same(interface['nominals'],provider['nominals'],'product nominal metadata')
        root=[p for p in interface['procedures'] if p['name']=='surface_export'];need(len(root)==1,'unique callable')
        same([p for p in interface['procedures'] if p['name']!='surface_export'],provider['procedures'],'complete provider API in product')
        p=root[0];same(sorted(p),['formals','keyParams','name','orderParams','params'],'procedure fields')
        same([p[k] for k in ('params','keyParams','orderParams')],[[],[],[]],'generic callable')
        same([{k:f[k] for k in ('ty','entry','ok','err')} for f in p['formals']],
             [dict(ty=dict(kind='word'),entry=True,ok=True,err=True)]*arity+
             [dict(ty=dict(kind='word'),entry=False,ok=True,err=False)]*2,'Result2 exact masks')
        for i,f in enumerate(p['formals']):
            need(set(['name','ty','entry','ok','err','loanFrom'])<=set(f)<=set(['name','ty','entry','ok','err','loanFrom','valueInput'])
                 and f['loanFrom'] is None,'formal dependency/fields')
            need(type(f['name']) is str and f['name'],'formal name')
            need(f.get('valueInput') is True if i<arity and style=='inline' else f.get('valueInput') is None or f.get('valueInput') is False,'style-aware val ABI')
        need(len({f['name'] for f in p['formals']})==len(p['formals']),'aliased actual formal names')

    def preflight(self):
        r=self.r
        same(set(r),set('format status phase source_revision fixture_revision core_tools_built_from tools artifacts_relative commands '
            'git_commands guards files cleanup retirement_inspection_retries failures first_failure source_inputs source_objects '
            'observations APIs validated_stages tool_files remaining_outputs environment counts_executed guard_elision_claim limits '
            'runtime_trust profile provider_profiles units admissions planned selected_environment Core_source_correspondence prerequisites '
            'variant_root_materialization completed_actors validated_actors'.split()),'unknown/partial producer report fields')
        same(r['profile'],dict(styles=['inline','shared'],native=['O0','O2'],WordGroup='explicit internal opt-in only',
             untracked_discovery='full at every source/tool boundary and final; tracked-only at registered native ELF calls'),'fixed finite profile')
        same(r['environment'],dict(ASAN_OPTIONS='detect_leaks=1:halt_on_error=1:abort_on_error=1',
             UBSAN_OPTIONS='halt_on_error=1:print_stacktrace=1'),'retained base environment metadata')
        tree=ast.parse(frozen(PRODUCER,HERE+'replay.py'))
        for key in ('limits','runtime_trust'):
            literals=[n.value.value for n in ast.walk(tree) if isinstance(n,ast.keyword) and n.arg==key and
                      isinstance(n.value,ast.Constant) and type(n.value.value) is str]
            need(len(literals)==1,'ambiguous frozen producer limit');same(r[key],literals[0],'fixed authority/trust limits')
        same([r[k] for k in ('format','status','phase','source_revision','fixture_revision','core_tools_built_from')],
             ['pattern-scope-replay/1','passed-finite-pattern-scope-replay','pattern-scope-composition',PRODUCER,FIXTURE,BUILD],
             'source pin/status/profile')
        same(r['artifacts_relative'],RUN_REL,'original output identity')
        same([r[k] for k in ('failures','first_failure','remaining_outputs','retirement_inspection_retries')],[[],None,[],[]],'failure/cleanup state')
        same([r[k] for k in ('counts_executed','guard_elision_claim')],[True,False],'scope flags')
        same([r[k] for k in ('source_objects','APIs','validated_stages')],[{},[],[]],'unexpected producer metadata')
        self.review=decode(self.input(REVIEW,HERE+'core-intake.json'))
        same(blob(frozen(REVIEW,HERE+'core-intake.json').encode()),REVIEW_BLOB,'fixed review blob')
        same(r['Core_source_correspondence'],self.norm_data(self.review),'offered Core authority differs from fixed Git approval')
        same(self.review['status'],'Root-approved-exact-intake-not-fresh-build','unapproved intake')
        same(self.g('rev-parse',PRODUCER+':core').strip(),self.review['reviewed_core_tree'],'producing Core tree')
        same(self.g('rev-parse',BUILD+':core').strip(),self.review['actual_build_core_tree'],'actual build Core tree')
        changes=self.review['changed_paths']
        same(self.g('diff','--name-only','--no-renames',BUILD,PRODUCER,'--','core').splitlines(),[x['path'] for x in changes],'reviewed Core delta')
        for row in changes:
            for pin,key in ((BUILD,'before'),(PRODUCER,'after')):
                same(self.g('rev-parse',pin+':'+row['path']).strip(),row[key],'reviewed changed blob')
                same(self.g('ls-tree',pin,'--',row['path']).split()[0],row[key+'_mode'],'reviewed changed mode')
        critical=self.review['unchanged_compiler_runtime_tool_build_and_embedded_inputs'];need(len(critical)==16,'critical inventory')
        for row in critical:
            for pin in (BUILD,PRODUCER):same(self.g('rev-parse',pin+':'+row['path']).strip(),row['before'],'critical input')
            same(row['before'],row['after'],'critical changed')
        apath='surface/tests/context/focused-edits/facts/ordinary-build-approval.json'
        approved=decode(self.input(APPROVAL,apath))['build']
        build_raw=self.read('actual-build.json');same(blob(build_raw),approved['report_blob'],'fixed actual build receipt')
        self.artifact('$RUN_ROOT/actual-build.json',role='fixed-approved-actual-build-receipt')
        build=decode(build_raw,True)
        same(build['tool_artifacts'],approved['tool_artifacts'],'full historical ELF objects')
        same([build[k] for k in ('revision','core_tree','status','exit_code')],
             [BUILD,self.review['actual_build_core_tree'],'passed',0],'actual build identity/status')
        same(self.review['tool_artifacts'],[dict(path='core/.lake/build/bin/'+n,bytes=x['bytes'],blob=x['blob'])
             for n,x in zip(('vive','declarations','nativeC'),approved['tool_artifacts'])],'portable ELF projection')
        need(len(r['tool_files'])==7,'tool identity inventory')
        same(set(r['tool_files']),set(self.tools.values())|{'$VIVE_ROOT/core/.lake/build/bin/'+n for n in ('vive','declarations','nativeC')},'tool file paths')
        for n,record in zip(('vive','declarations','nativeC'),approved['tool_artifacts']):
            s=record['identity'];same(r['tool_files']['$VIVE_ROOT/core/.lake/build/bin/'+n],[s[0],s[1],s[2],s[3],stat.S_IMODE(s[5])],'Core historical tool stat')
        sources=[]
        for path in [*HELPERS,HERE+'replay.py',OLD+'runtime.py',ADIR+'adapters.py',OLD+'reference.py','surface/tests/results/Reference.lean']:
            sources.append(self.bind(PRODUCER,path))
        for line in self.g('ls-tree','-r',FIXTURE,'--',HERE).splitlines():
            header,path=line.split('\t');need(header.split()[:2]==['100644','blob'],'frozen fixture mode')
            sources.append(self.bind(FIXTURE,path))
        same(r['source_inputs'],sources,'complete frozen source/helper inventory')
        self.packet=decode(frozen(FIXTURE,HERE+'cases.json'));self.groups=groups(self.packet)
        for path in (ADIR+'adapters.py',OLD+'reference.py'):
            self.artifact('$RUN_ROOT/adapter-tree/'+path,self.norm(self.input(ADAPTER,path)),'qualified-raw-leaf-helper')
        for path in (ADIR+'observer.c',OLD+'observer.c'):
            self.artifact('$RUN_ROOT/observer-tree/'+path,self.norm(self.input(ADAPTER,path)),'qualified-physical-FILE-observer')
        self.artifact('$RUN_ROOT/transport/result.c',self.norm(self.input(TRANSPORT,SCOPES+'transport/result.c')),'typed-Result2-transport')
        for name,expected in [('reader','7e6f2b98b099dfd50b73e3fd4e8b9c6ec6b45669'),('transport','d39e08c1e746bd6e37398e13503ea8e2f7b9c302')]:
            raw=self.read('prerequisites/'+name+'.json');same(blob(raw),expected,'fixed historical prerequisite')
            self.artifact('$RUN_ROOT/prerequisites/'+name+'.json',role='historical-qualified-prerequisite')
        same(r['prerequisites'],dict(raw_reader='pure-recount-passed-historical-5d',typed_Result2='pure-recount-passed-historical-d9',record_only_tools=True),'prerequisite authority scope')
        self.providers={};tree='$RUN_ROOT/provider-tree/'
        for name in ('reader','word_group','migration','variant'):
            offered=self.review['provider_profiles'][name];closure=[]
            for row in offered['closure']:
                if row['kind']=='import-only-materialization':
                    template=frozen(FIXTURE,row['template_path']);path=tree+HERE+'providers/reader-variant.vive'
                    replacement=posixpath.relpath(tree+row['target_repository_path'],posixpath.dirname(path))
                    text=template.replace('@QUALIFIED_VARIANT_PROVIDER@',replacement)
                    same(self.r['variant_root_materialization'],dict(template=row['template_path'],replacement=replacement,
                         bytes=len(text.encode()),blob=blob(text.encode()),historical_bytes=row['bytes'],historical_blob=row['blob']),'variant sole-token relocation')
                else:
                    text=self.g('show',row['source_git']+':'+row['path']);path=tree+row['path']
                    same([len(text.encode()),blob(text.encode())],[row['bytes'],row['blob']],'provider member Git identity')
                    same(self.g('ls-tree',row['source_git'],'--',row['path']).split()[0],row['mode'],'provider member mode')
                self.artifact(path,self.norm(text),'complete-reviewed-provider-member');closure.append([path,self.norm(text)])
            root=closure[0][0];self.core_check(root,'provider-'+name+'-check')
            interface=self.snapshot(root,'provider-'+name+'-snapshot',closure)
            encoded=(canonical(interface)+'\n').encode()
            same([len(encoded),blob(encoded),hashlib.sha256(encoded).hexdigest()],
                 [offered['interface'][k] for k in ('bytes','blob','sha256')],'whole approved provider interface')
            self.providers[name]=dict(root=root,closure=closure,interface=interface,
                                     snapshot='$RUN_ROOT/snapshots/provider-'+name+'-snapshot.json')
            same(r['provider_profiles'][name],dict(root=root,snapshot=self.providers[name]['snapshot'],source_count=len(closure),
                 interface_identity=offered['interface'],sources=[dict(path=p,bytes=len(t.encode()),blob=blob(t.encode())) for p,t in closure]),'provider descriptor')
        same(set(r['provider_profiles']),set(self.providers),'provider profile inventory')
        self.reader=tree+HERE+'providers/reader.vive'

    def refusal(self,value,case):
        same(value['status'],'rejected','admission status')
        diag=value['diagnostic'];same(diag['code'],case['expected']['code'],'independent admission code')
        need(set(diag)=={'code','message','line','column','source'} and type(diag['message']) is str and diag['message'], 'complete Diagnostic.record')
        need(type(diag['line']) is int and type(diag['column']) is int and diag['line']>0 and diag['column']>0,'diagnostic coordinate type')
        path=HERE+case['source']
        if case.get('id','').startswith(('C17','C18')):path=posixpath.dirname(path)+'/'+diag['source']
        else:same(diag['source'],posixpath.basename(path),'diagnostic authored file')
        lines=frozen(FIXTURE,path).splitlines();need(diag['line']<=len(lines),'diagnostic line bounds')
        need(type(value['token_text']) is str and lines[diag['line']-1][diag['column']-1:].startswith(value['token_text']), 'diagnostic token/span')
        expected={'status','diagnostic','token_text'}
        if case.get('provider_profile')=='variant':
            expected.add('actual_VariantCall_before_check')
            same(value['actual_VariantCall_before_check'],dict(procedure='replace_key',inputs=['resident','candidate'],
                formals=['resident','candidate','choice'],result='choice',storage='BTreeSetReplace<word>',copyable=True,
                alternatives=[['Inserted',[]],['Displaced',['Key']],['Refused',['Key']]]),'genuine VariantCall plan before refusal')
            same(value['token_text'],'Displaced','C14 selected pattern');need('variant-backed' in diag['message'],'C14 causal refusal')
        same(set(value),expected,'admission extra/partial payload')

    def admissions_run(self):
        for c in self.packet['cases']:
            if 'entry' in c:continue
            label=c['id'];profile=c.get('provider_profile','reader');path='$VIVE_ROOT/'+HERE+c['source']
            rejected=c['expected']['admission']=='refused'
            value=self.source('check',path,profile,label,variant=profile=='variant',refusal=rejected)
            if rejected:self.refusal(value,c)
            else:same(value,self.check_literal(profile),'C01 full Source check')
            self.admissions.append(dict(case=label,actual=value))
            if not rejected:
                for style in ('inline','shared'):
                    core='$RUN_ROOT/admission-migration/'+style+'/client.vive'
                    value=self.source('emit',path,profile,label+'-'+style+'-emit',entry='run',style=style,output=core)
                    same(value,dict(status='emitted',core_admission='not-run',experimental_word_outcomes=False),'C01 emit mode')
                    self.artifact(core,role='fresh-migration-Core');self.mapping(core)
                    self.core_check(core,label+'-'+style+'-Core-check')
                    iface=self.snapshot(core,label+'-'+style+'-snapshot',[[core,self.files[core]['text']],*self.providers[profile]['closure']])
                    self.product(iface,profile,5,style)
        for policy in ('keep','replace'):
            source=self.packet['cases'][9]['sources'][policy];label='WordGroup-flag-off-'+policy
            value=self.source('check','$VIVE_ROOT/'+HERE+source,'word_group',label,word=False,refusal=True)
            self.refusal(value,dict(source=source,expected=dict(code='S_LIBRARY')))
            same(value['token_text'],'triple','WordGroup flag-off cause')
            self.admissions.append(dict(case=label,actual=value))
        same(self.r['admissions'],self.admissions,'admission record history')

    def mapping(self,core):
        path=core[:-5]+'.map.json';text=self.artifact(path,role='fresh-source-map');value=decode(text)
        same(set(value),{'mappings'},'map envelope')
        lines=self.files[core]['text'].splitlines()
        need(type(value['mappings']) is list and value['mappings'],'empty source map')
        for row in value['mappings']:
            need(type(row['core_line']) is int and 1<=row['core_line']<=len(lines),'map Core bounds')
            need(type(row['line']) is int and row['line']>0 and type(row['column']) is int and row['column']>0,'map authored coordinate')

    def runtime_run(self):
        seen=set();offered_units=self.r['units'];unit_index=0
        for number,g in enumerate(self.groups,1):
            source='$VIVE_ROOT/'+HERE+g['source'];profile=g['profile'];provider=self.providers[profile]
            if source not in seen:
                same(self.source('check',source,profile,'source-'+str(number)+'-check'),self.check_literal(profile),'normal Source check')
                seen.add(source)
            same(self.source('api',source,profile,'source-'+str(number)+'-api',entry=g['entry']),self.api(g),'literal complete selected API')
            for style in ('inline','shared'):
                label='unit-%02d-%s'%(number,style);directory='$RUN_ROOT/'+label;core=directory+'/client.vive'
                arity=len(g['rows'][0]['inputs'])
                value=self.source('emit',source,profile,label+'-emit',entry=g['entry'],style=style,output=core)
                same(value,dict(status='emitted',core_admission='not-run',experimental_word_outcomes=profile=='word_group'),'emission mode/status')
                self.artifact(core,role='fresh-Source-Core');self.mapping(core);self.core_check(core,label+'-check')
                iface=self.snapshot(core,label+'-snapshot',[[core,self.files[core]['text']],*provider['closure']]);self.product(iface,profile,arity,style)
                need(unit_index<len(offered_units),'missing independent unit');unit=offered_units[unit_index];unit_index+=1
                expected=dict(id=label,source=g['source'],profile=profile,entry=g['entry'],policy=g['policy'],treatment=g['treatment'],style=style,core=core,rows=g['rows'])
                same({k:v for k,v in unit.items() if k!='native_ELFs'},expected,'unit/history/rows identity')
                for i,row in enumerate(g['rows'],1):self.reference(label,row,i,core,provider,directory)
                export=['$VIVE_ROOT/core/.lake/build/bin/nativeC','export',core,'surface_export','vive_r2_entry']
                for suffix,grant in [('missing',None),('Source',source),('importing',provider['root'] if profile=='word_group' else core)]:
                    self.actor(label+'-denial-'+suffix,export+([] if grant is None else ['--trust-foreign-module',grant]),'denial')
                generated=self.actor(label+'-export',export+['--trust-foreign-module',self.reader])
                self.codec.check_c_abi(generated,arity)
                self.artifact(directory+'/generated.c',generated,'actual-typed-Result2-C-export')
                need(len(unit['native_ELFs'])==2,'native output inventory')
                for mode_index,(mode,flags) in enumerate(MODES.items()):
                    binary=directory+'/native-'+mode
                    argv=[self.tools['cc'],'-std=c11',*flags,'-Werror=implicit-function-declaration',
                        '-Werror=incompatible-pointer-types','-DVIVE_OBSERVER_REPORT','-DVIVE_R2_INPUT_WORDS='+str(arity),
                        '-I','$VIVE_ROOT/core/runtime',directory+'/generated.c','$RUN_ROOT/transport/result.c',
                        '$RUN_ROOT/observer-tree/'+ADIR+'observer.c','-o',binary]
                    same(self.actor(label+'-'+mode+'-build',argv,timeout=300),'','build stdout')
                    elf=unit['native_ELFs'][mode_index]
                    same(set(elf),{'path','bytes','blob','identity'},'ELF receipt fields');same(elf['path'],binary,'ELF path')
                    need(type(elf['bytes']) is int and elf['bytes']>0 and re.fullmatch('[0-9a-f]{40}',elf['blob']), 'ELF object identity')
                    s=elf['identity'];need(type(s) is list and len(s)==6 and all(type(n) is int for n in s) and s[2]==elf['bytes'] and
                        stat.S_ISREG(s[5]) and s[5]&0o111,'completed ELF stat')
                    for i,row in enumerate(g['rows'],1):
                        actual=decode(self.actor(label+'-'+mode+'-'+str(i),[binary,*map(str,self.codec.native_arguments(row))],timeout=30,native=True))
                        same(actual,self.codec.native_literal(row,'result'),'native result/error0/events/custody/physical/sentinels: '+label+'/'+row['id'])
                        self.observations.append(dict(backend='native',unit=label,mode=mode,history=row['id'],actual=actual))
                    self.cleanup.append((binary,label+'-'+mode+'-'+str(len(g['rows'])),elf))
                self.units.append(expected)
        same(unit_index,len(offered_units),'extra units')

    def reference(self,label,row,i,core,provider,directory):
        prefix=label+'-Reference-'+str(i);directory+='/Reference/'+str(i)
        original=self.files[self.reader]['text'];scripted=directory+'/reader.vive'
        text,_=self.tape.scripted_provider(original,row['provider'])
        self.artifact(scripted,text,'raw-leaf-only-script');self.core_check(scripted,prefix+'-reader-check')
        if provider['root']==self.reader:replacement=scripted
        else:
            replacement=directory+'/provider.vive'
            wrapper,changes=self.imports.project_imports(self.files[provider['root']]['text'],provider['root'],replacement,self.reader,scripted)
            self.artifact(replacement,wrapper,'import-only-provider-wrapper');self.core_check(replacement,prefix+'-wrapper-check')
            same(decode(self.artifact(directory+'/wrapper-projection.json',role='reversible-wrapper-import-projection')),changes,'reversible wrapper projection')
        projected=directory+'/client.vive'
        text,changes=self.imports.project_imports(self.files[core]['text'],core,projected,provider['root'],replacement)
        self.artifact(projected,text,'fresh-product-import-only-Reference-projection')
        same(decode(self.artifact(directory+'/client-projection.json',role='reversible-client-import-projection')),changes,'reversible client projection')
        self.core_check(projected,prefix+'-client-check')
        stdout=self.actor(prefix,[self.tools['lake'],'env',self.tools['lean'],'--run','$VIVE_ROOT/surface/tests/results/Reference.lean',
                                  projected,'surface_export',','.join(map(str,row['inputs']))],timeout=300)
        actual=[decode(line) for line in stdout.splitlines()]
        same(actual,[self.codec.reference_literal(row,'result')],'Reference literal/trap/Fault: '+prefix)
        self.observations.append(dict(backend='Reference',unit=label,history=row['id'],actual=actual))

    def finish(self):
        for name,p in self.providers.items():
            self.core_check(p['root'],'provider-'+name+'-final-check')
            same(self.snapshot(p['root'],'provider-'+name+'-final-snapshot',p['closure']),p['interface'],'final interface freshness')
        same([self.position,len(self.commands)],[809,809],'complete attempted actor plan')
        same([sum(x['backend']==kind for x in self.observations) for kind in ('Reference','native')],[102,204],'independent observations')
        same(self.r['observations'],self.observations,'observation records/history order')
        same([self.r['completed_actors'],self.r['validated_actors']],[809,809],'reported actor totals disagree')
        same(self.r['planned'],dict(runtime_units=26,Reference=102,native=204,native_ELFs=52,histories_per_style=51,
             admission_cases=9,WordGroup_flag_off=2,target_actors=809),'reported plan disagrees with independently replayed matrix')
        same(len(self.r['cleanup']),52,'retirement count')
        for actual,(path,after,elf) in zip(self.r['cleanup'],self.cleanup):
            same({k:actual[k] for k in ('path','after','consumers','removed','absent','bytes')},
                 dict(path=path,after=after,consumers=[],removed=True,absent=True,bytes=elf['bytes']),'retirement/custody identity')
            need(type(actual['allocated_bytes']) is int and actual['allocated_bytes']>=actual['bytes'] and actual['allocated_bytes']%512==0,'allocated output bytes')
            for observation in actual['process_inspections']:
                same(set(observation),{'pid','identity','matched'},'process inspection fields')
                need(type(observation['pid']) is int and observation['pid']>0 and observation['identity']=='cmdline-fallback' and observation['matched'] is False,'unsafe retirement inspection')
            local=self.out/path[len('$RUN_ROOT/'):]
            need(not local.exists() and not local.is_symlink(),'retired output exists in selected evidence tree')
        self.guards.append(dict(phase='final',untracked='full'));same(self.r['guards'],self.guards,'guard sampling/actor order')
        for guard in self.guards:
            self.git_expected[('rev-parse','HEAD')]+=1
            self.git_expected[('status','--porcelain','--untracked-files='+('no' if guard['untracked']=='source-boundary-sampled' else 'normal'))]+=1
        same(Counter(tuple(c['argv'][1:]) for c in self.r['git_commands']),self.git_expected,'complete Git/source guard inventory')
        for row in self.r['git_commands']:
            need(row['argv'][0]=='git','Git executable');args=tuple(row['argv'][1:])
            if args==('rev-parse','HEAD'):expected=PRODUCER+'\n'
            elif args[0]=='status':expected=''
            else:expected=self.norm(git(*args))
            same(row,dict(argv=['git',*args],cwd='$VIVE_ROOT',timeout=30,outcome='completed',returncode=0,stdout=expected,stderr=''),'raw Git guard/source provenance')
        same(set(self.files),self.expected_files,'retained artifact inventory')
        actual=set()
        for path in self.out.rglob('*'):
            need(not path.is_symlink(),'symlink in restored evidence')
            if path.is_file():actual.add('$RUN_ROOT/'+path.relative_to(self.out).as_posix())
        same(actual,self.expected_files|self.streams|{'$RUN_ROOT/report.json'},'missing/extra physical saved members')
        return dict(status='passed-offline-normal02-pattern-scope',actors=809,Reference=102,native=204,
                    retirements=52,allocated_bytes=sum(x['allocated_bytes'] for x in self.r['cleanup']),
                    files=len(actual),producer=PRODUCER,Source_Python='normal children; no optimized Source claim',
                    reader_python_optimize=sys.flags.optimize,
                    limits='Ordinary saved producer/tool/OS trust. No target rerun, cryptographic seal, native theorem or new public authority.')


def first_attempt(path,origin):
    need(path.resolve()==path and path.is_dir(),'first attempt evidence missing/redirected')
    r=decode((path/'report.json').read_bytes())
    same(r['source_revision'],'e2ed256bd04ff0383ce4082dfc09af39b034aecb','first attempt producer')
    failure=dict(stage='preflight',type='TypeError',message='Object of type PosixPath is not JSON serializable')
    same([r[k] for k in ('status','first_failure','failures','commands','cleanup','remaining_outputs')],
         ['failed-pattern-scope-replay',failure,[failure],[],[],[]],'preserved first zero-target preflight failure')
    same(r['artifacts_relative'],RUN_REL.removesuffix('-02')+'-01','first attempt original path identity')
    same(len(r['files']),16,'first attempt retained member count')
    source_rows=r['source_inputs'];need(len(source_rows)==46 and len({x['path'] for x in source_rows})==46,'first attempt source inventory')
    for row in source_rows:
        pin=FIXTURE if row['path'].startswith(HERE) and row['path']!=HERE+'replay.py' else r['source_revision']
        same(row['revision'],pin,'first attempt input producing pin')
        same(row['blob'],git('rev-parse',pin+':'+row['path']).strip(),'first attempt source blob')
        same(row['text'],frozen(pin,row['path']),'first attempt source bytes')
    old=str(origin)+'/'+r['artifacts_relative']
    norm=lambda text:str(text).replace(old,'$RUN_ROOT').replace(str(origin),'$VIVE_ROOT')
    expected={'report.json'}
    for row in r['files']:
        need(row['path'].startswith('$RUN_ROOT/'),'first attempt member path');relative=row['path'][len('$RUN_ROOT/'):]
        need(posixpath.normpath(relative)==relative and '..' not in PurePosixPath(relative).parts,'first member escape')
        p=path/relative;need(p.resolve()==p and p.is_file(),'missing first attempt member')
        same(norm(p.read_text()),row['text'],'first attempt retained member changed');expected.add(relative)
    same({p.relative_to(path).as_posix() for p in path.rglob('*') if p.is_file()},expected,'first attempt inventory')
    return dict(status='preserved-separate-preflight-failure',target_actors=0,files=len(expected))


def audit(artifacts,origin=Path('/home/shahzad/~~/vive'),first=None):
    need(origin.is_absolute() and str(origin)==posixpath.normpath(str(origin)),'canonical original path basis required')
    a=Audit(artifacts,origin);a.preflight();a.admissions_run();a.runtime_run();result=a.finish()
    first=first if first is not None else artifacts.with_name(artifacts.name.removesuffix('-02')+'-01')
    result['first_attempt']=first_attempt(first,origin);return result


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--artifacts',type=Path,required=True)
    p.add_argument('--origin-root',type=Path,default=Path('/home/shahzad/~~/vive'));p.add_argument('--first-attempt',type=Path)
    a=p.parse_args();print(json.dumps(audit(a.artifacts.absolute(),a.origin_root,a.first_attempt),sort_keys=True));return 0


if __name__=='__main__':raise SystemExit(main())
