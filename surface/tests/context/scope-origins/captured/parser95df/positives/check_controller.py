# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent finite fake-effects checks; never run the live controller."""
import argparse
import ast
from contextlib import ExitStack
from copy import deepcopy
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import sys
from types import ModuleType, SimpleNamespace as NS
from unittest.mock import patch

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[6]
SOURCE_BYTES = 28293
SOURCE_BLOB = '009a75563dbc154410ab3f06afe4a98794707542'
PACKET = ROOT/'surface/tests/context/scope-origins/captured/parser95df/positives'
RESULTS = []
GUARDS = dict(process=0, signal=0, network=0, Source=0, real_write=0)


def require(value, reason):
    if not value: raise AssertionError(reason)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode()+b'\n'


def audit(event, args):
    category = None
    if event in ('subprocess.Popen', 'os.system', 'os.posix_spawn', 'os.fork'): category='process'
    elif event in ('os.kill', 'os.killpg'): category='signal'
    elif event.startswith('socket.'): category='network'
    elif event == 'import' and (args[0]=='surface' or args[0].startswith('surface.')): category='Source'
    elif event == 'open' and ((isinstance(args[1],str) and any(c in args[1] for c in 'wax+')) or (isinstance(args[2],int) and args[2] & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC))): category='real_write'
    elif event in ('os.mkdir', 'os.chmod', 'os.rename', 'os.remove', 'os.rmdir', 'os.symlink'): category='real_write'
    if category:
        GUARDS[category]+=1
        raise AssertionError('forbidden real effect: '+event)


def positive(case, label, call):
    value=call();RESULTS.append(dict(case=case, label=label, outcome='positive'));return value


def refusal(case, label, reason, call):
    try: call()
    except ValueError as error:
        require(bool(str(error)), 'empty incidental refusal')
        require(reason in str(error), 'wrong controlled refusal: '+repr(error))
        RESULTS.append(dict(case=case,label=label,outcome='refusal',reason=str(error)));return
    raise AssertionError('missing controlled refusal: '+case+'/'+label)


SOURCE = (HERE/'check.py').read_bytes()
require(len(SOURCE)==SOURCE_BYTES and blob(SOURCE)==SOURCE_BLOB, 'externally selected controller bytes')
ast.parse(SOURCE)
manifest_raw=(PACKET/'MANIFEST.json').read_bytes()
require(blob(manifest_raw)=='dd831c35f40f615dda45b4826a40c45ad7c44016', 'frozen packet manifest')
DATA={}
for row in json.loads(manifest_raw)['files']:
    raw=(PACKET/row['path']).read_bytes()
    require(len(raw)==row['bytes'] and blob(raw)==row['blob'], 'frozen packet member')
    DATA[row['path']]=json.loads(raw)
APPROVAL=(ROOT/'surface/tests/context/scope-origins/captured/parser95df/approval.json').read_bytes()
require(blob(APPROVAL)=='b986224d996956bfdb54d78f4b0e4f695f54675c', 'fixed external approval')
INSTALL_ROOT=Path('/tmp/vive-parser95df-encoding-20261108-01/installation')
# Inert data bytes only: no bootstrap/bundle source is imported or executed.
INSTALL={p:(INSTALL_ROOT/p).read_bytes() for p in ('approval.json','profile.json','bundle.json','manifest.json','captured_loader.py')}
require(INSTALL['approval.json']==APPROVAL, 'selected data installation approval')
PROCESS_RAW=(ROOT/'surface/tests/cross_layer/linux_processes.py').read_bytes()
OS_RAW=(ROOT/'surface/tests/cross_layer/process-smoke/approval.json').read_bytes()
require(blob(PROCESS_RAW)=='ac4b2db41d7bb290bc9c78144357560458f64e59', 'helper read as data only')
require(blob(OS_RAW)=='f3b1d26cf8ffc257fed68ca4a40b4d8d8edf37c7', 'fixed OS approval data')
FACTS={r['id']:r['expected_facts'] for r in DATA['ORIGINAL-POSITIVES.json']['records']}
LITERALS=DATA['ACTORS.json']['actors']
REPLIES=[]
for row in LITERALS:
    result={**deepcopy(DATA['DEPENDENCY-BASE.json']['result_base']), 'facts':deepcopy(FACTS[row['manual_id']]),
            'dependencies':{**deepcopy(DATA['DEPENDENCY-BASE.json']['base']), **deepcopy(row['dependency_values'])}}
    reply={**deepcopy(DATA['HEADERS.json']['by_mode'][str(row['mode'])]), 'result':result}
    require(len(wire(reply))==row['expected_reply_framing']['bytes'] and blob(wire(reply))==row['expected_reply_framing']['blob'], 'independent manual W assembly')
    REPLIES.append(reply)


class FakeIO(io.BytesIO):
    def __init__(self, fake, fd): super().__init__();self.fake=fake;self.fd=fd
    def fileno(self): return self.fd
    def close(self):
        if not self.closed: self.fake.files[self.fake.fds[self.fd]]['raw']=self.getvalue()
        super().close()


class Fake:
    """One fixed fixture's in-memory effects, not a filesystem implementation."""
    def __init__(self):
        self.m=ModuleType('_pure_parser_controller');self.m.__file__=str(ROOT/'surface/tests/context/scope-origins/captured/parser95df/positives/check.py')
        exec(compile(SOURCE,self.m.__file__,'exec',dont_inherit=True),self.m.__dict__)
        self.actual_save=self.m.Controller.save
        self.files={};self.dirs={};self.aliases={};self.fds={};self.next_inode=100
        self.events=[];self.status=b'';self.head='1'*40;self.tree=self.m.COMPILER_TREE
        self.stream_fault=None;self.reader_fault=None;self.mkdir_fault=None;self.save_fault=None
        self.init_calls=0;self.transport_calls=0;self.loaded=[];self.stack=ExitStack()
        self.reader=NS(expected_request=self.expected_request,expected_reply=self.expected_reply,receive=self.receive)
        self.python=Path('/fake/python');self.canonical=Path('/fake/python-canonical')
        self.directory(Path('/'));self.directory(Path('/tmp'));self.directory(ROOT)
        for p in (self.m.INSTALLED,ROOT/'surface/compiler',ROOT/'surface/tools'): self.directory(p)
        self.add(ROOT/'surface/compiler/parser.py',b'frozen compiler')
        self.add(ROOT/'surface/tools/tool.py',b'frozen tool')
        self.add(self.canonical,b'fake interpreter');self.add(Path('/usr/bin/git'),b'fake git')
        self.aliases[self.python]=self.canonical
        self.add(self.python,b'logical',mode=stat.S_IFLNK|0o777)
        for name,raw in INSTALL.items():self.add(self.m.INSTALLED/name,raw)
        self.add(Path(DATA['DEPENDENCY-BASE.json']['base']['query']['requested_artifact']),b'query')
        self.add(Path(DATA['DEPENDENCY-BASE.json']['base']['query']['requested_build_record']),b'owner')
        self.sources={self.m.HERE+'check.py':SOURCE,self.m.MANIFEST['path']:manifest_raw,self.m.APPROVAL['path']:APPROVAL,
                      self.m.PROCESS['path']:PROCESS_RAW,self.m.OS_APPROVAL['path']:OS_RAW}
        self.sources.update({self.m.HERE+name:(PACKET/name).read_bytes() for name in DATA})
        for key,raw in (('ROOT_SELECTION',b'placeholder'),('READER_SOURCE',b'fake verified reader'),('CONSUMER_SOURCE',b'fake verified pure consumer')):
            path='fake/'+key+'.json';setattr(self.m,key,dict(git='2'*40,path=path,bytes=len(raw),blob=blob(raw)));self.sources[path]=raw
        for name,raw in self.sources.items():self.add(ROOT/name,raw)
        self.authority=self.authority_record()
        raw=wire(self.authority);self.sources[self.m.ROOT_SELECTION['path']]=raw
        self.m.ROOT_SELECTION.update(bytes=len(raw),blob=blob(raw));self.add(ROOT/self.m.ROOT_SELECTION['path'],raw)

    def directory(self,path,mode=0o700):
        if path not in self.dirs:
            self.next_inode+=1;self.dirs[path]=[1,self.next_inode,0,10,10,stat.S_IFDIR|mode]

    def add(self,path,raw,mode=stat.S_IFREG|0o600):
        self.next_inode+=1;self.files[path]=dict(raw=raw,identity=[1,self.next_inode,len(raw),10,10,mode])

    def fact(self,path,retain=False):
        row=self.files.get(path)
        if row is None:raise ValueError('missing fake selected file')
        if not stat.S_ISREG(row['identity'][-1]):raise ValueError('nonregular selected file')
        raw=row['raw'];ident=deepcopy(row['identity']);ident[2]=len(raw)
        return dict(bytes=len(raw),blob=blob(raw),identity=ident),raw if retain else None

    def info(self,path):
        values=self.dirs.get(path) or self.files[path]['identity']
        return NS(st_dev=values[0],st_ino=values[1],st_size=values[2],st_mtime_ns=values[3],st_ctime_ns=values[4],st_mode=values[5],st_uid=123,st_nlink=1)

    def children(self,path):return sorted(p for p in {*self.files,*self.dirs} if p.parent==path and p!=path)
    def descendants(self,path):return sorted(p for p in {*self.files,*self.dirs} if p!=path and p.is_relative_to(path))
    def resolve(self,path,strict=False):return self.aliases.get(path,path)
    def mkdir(self,path,mode):
        self.events.append(('mkdir',str(path),mode))
        if self.mkdir_fault==path:raise OSError('fake workers mkdir failure')
        require(path not in self.dirs and path not in self.files,'fake mkdir must be fresh')
        self.directory(path,mode & ~0o022)
    def chmod(self,path,mode):self.dirs[path][-1]=stat.S_IFDIR|mode;self.events.append(('chmod',str(path),mode))
    def open(self,path,flags,mode=0o777):
        require(flags & os.O_EXCL and flags & os.O_NOFOLLOW,'exclusive nofollow fake writes')
        require(path not in self.files,'fake exclusive collision');self.add(path,b'',stat.S_IFREG|(mode & ~0o022))
        fd=100+len(self.fds);self.fds[fd]=path;return fd
    def fchmod(self,fd,mode):self.files[self.fds[fd]]['identity'][-1]=stat.S_IFREG|mode

    def authority_record(self):
        m=self.m
        def external(path):return dict(path=str(path),**self.fact(path)[0])
        python={**self.fact(self.canonical)[0], 'invocation':str(self.python),'canonical':str(self.canonical),'logical_identity':deepcopy(self.files[self.python]['identity'])}
        # Query byte objects are synthetic; external_file exercises the actual
        # fixed historical byte constraints in a separate controlled adapter.
        return dict(schema='Root-parser95df-positive-execution/1',artifacts=str(m.OUTPUT),case_root=str(m.BASE),packet=m.MANIFEST,
            reader=m.READER_SOURCE,consumer=m.CONSUMER_SOURCE,process_approval=m.OS_APPROVAL,interpreter=python,git_tool=external(Path('/usr/bin/git')),
            query={k:external(Path(DATA['DEPENDENCY-BASE.json']['base']['query'][p])) for k,p in [('artifact','requested_artifact'),('owner','requested_build_record')]},
            installation=dict(directory=str(m.INSTALLED),directory_identity=deepcopy(self.dirs[m.INSTALLED]),files={n:self.fact(m.INSTALLED/n)[0] for n in INSTALL}),
            namespace_blob=blob(wire(self.namespace())[:-1]),worker_cwd=str(ROOT),worker_environment=deepcopy(m.ENV),live_stream_byte_cap=False,transport_scope=m.STREAM_SCOPE)

    def stamp(self,path):
        result={}
        if path not in self.dirs:return None
        for p in [path,*self.descendants(path)]:
            if p in self.dirs:result[str(p)]=dict(kind='directory',identity=deepcopy(self.dirs[p]),names=[x.name for x in self.children(p)])
            else:result[str(p)]=dict(kind='file',**self.fact(p)[0])
        return result
    def namespace(self):return {n:self.stamp(ROOT/n) for n in ('surface/compiler','surface/tools','surface/__pycache__')}
    def git(self,*args):
        self.events.append(('Git',*args))
        if args==('rev-parse','HEAD'):return (self.head+'\n').encode()
        if args==('status','--porcelain','--untracked-files=all'):return self.status
        if args[0]=='rev-parse':return ((self.m.COMPILER_TREE if args[1].startswith(self.m.COMPILER_GIT+':') else self.tree)+'\n').encode()
        if args[0]=='show':return self.sources[args[1].split(':',1)[1]]
        raise AssertionError('unexpected fake Git argv '+repr(args))
    def expected_request(self,id):
        value=deepcopy(next(r['request'] for r in LITERALS if r['id']==id))
        if self.reader_fault=='request':value['source']='/unselected.vive'
        return value
    def expected_reply(self,id):
        result=deepcopy(REPLIES[next(i for i,r in enumerate(LITERALS) if r['id']==id)])
        if self.reader_fault=='reply':result['result']['facts']['fake_unselected']=True
        return result
    def receive(self,id,**kwargs):
        expected=next(i for i,r in enumerate(LITERALS) if r['id']==id)
        self.m.same(json.loads(kwargs['stdout']),REPLIES[expected],'fake full manual W')
        return deepcopy(REPLIES[expected]['result']['facts'])
    def transport(self,*args,**kwargs):
        self.transport_calls+=1;i=self.transport_calls-1
        result=NS(stdout=wire(REPLIES[i]),stderr=b'',returncode=0)
        if self.stream_fault:self.stream_fault(i,result)
        return result
    def save(self,c):
        self.events.append(('save',c.report['status']))
        if self.save_fault:raise OSError('fake journal failure')
    def initialize(self):self.init_calls+=1
    def load_reader(self,*args):return NS(Reader=lambda root:self.reader),self.reader_modules
    def load(self,*args):self.loaded.append(args[-1]);return NS(run_process=self.transport)

    def __enter__(self):
        m=self.m;s=self.stack
        for name,value in [('inspect_file',self.fact),('initialize',self.initialize),('load_reader',self.load_reader),('load',self.load)]:s.enter_context(patch.object(m,name,value))
        for name,value in [('git',lambda c,*args:self.git(*args)),('save',lambda c:self.save(c))]:s.enter_context(patch.object(m.Controller,name,value))
        # Fixed query byte constraints are checked without allocating the real
        # 37MB image; all other external selection logic remains actual code.
        external=m.Controller.external_file
        def external_fake(c,row,path,expected=None):
            if expected is not None:
                require(expected in [dict(bytes=37839408,blob='720751b17e2af30bb204c480952f007eec9962aa'),dict(bytes=106884,blob='94f750fb6cdd88930206e962e282fb6b2fd83474')],'fixed historical query constraints')
            return external(c,row,path)
        s.enter_context(patch.object(m.Controller,'external_file',external_fake))
        for name,value in [('resolve',lambda p,strict=False:self.resolve(p,strict)),('is_dir',lambda p:p in self.dirs),('exists',lambda p:p in self.dirs or p in self.files),('is_symlink',lambda p:p in self.aliases),('lstat',lambda p:self.info(p)),('iterdir',lambda p:iter(self.children(p))),('rglob',lambda p,pattern:iter(self.descendants(p))),('chmod',lambda p,mode:self.chmod(p,mode))]:s.enter_context(patch.object(Path,name,value))
        for name,value in [('mkdir',self.mkdir),('geteuid',lambda:123),('access',lambda *args:True),('open',self.open),('fdopen',lambda fd,mode:FakeIO(self,fd)),('fchmod',self.fchmod)]:s.enter_context(patch.object(m.os,name,value))
        s.enter_context(patch.object(m.os.path,'lexists',lambda p:p in self.files or p in self.dirs or p in self.aliases))
        s.enter_context(patch.object(sys,'executable',str(self.python)))
        self.reader_modules={n:ModuleType(n) for n in ('surface','surface.tools','surface.tools.custody_observation','_parser_positive_reader')}
        s.enter_context(patch.dict(sys.modules,self.reader_modules))
        return self
    def __exit__(self,*args):return self.stack.__exit__(*args)
    def controller(self):
        return self.m.Controller(NS(root=ROOT,source_revision=self.head,artifacts=self.m.OUTPUT))
    def ready(self):
        c=self.controller();c.prepare_output();c.preflight();return c


def run_checks():
    for case,slot in [('C01','ROOT_SELECTION'),('C02','READER_SOURCE')]:
        with Fake() as f:
            setattr(f.m,slot,None)
            refusal(case,'pending before effects','selection pending',f.controller)
            require(not f.events and f.init_calls==0,'pending selector must precede effects')
    with Fake() as f:
        f.m.ROOT_SELECTION['status']='approved'
        refusal('C03','closed selector shape','selection pending',f.controller)
    with Fake() as f:
        c=f.controller();positive('C05','clean whole guard',lambda:c.guard('clean'))
        f.status=b'MM surface/compiler/parser.py\n'
        refusal('C04','index-only neighbor','complete index/worktree/untracked',lambda:c.guard('dirty'))
        f.status=b'';f.head='9'*40
        refusal('C06','HEAD changes','HEAD changed',lambda:c.guard('head'))
    with Fake() as f:
        c=f.controller();c.prepare_output();f.tree='9'*40
        refusal('C07','closed current compiler with unchanged fixed anchor','current compiler correspondence',c.preflight)
    with Fake() as f:
        c=f.ready();positive('C08','actual selected interpreter',lambda:c.guard('python-positive'))
        with patch.object(sys,'executable','/fake/other-alias'):
            refusal('C08','wrong logical alias','actual controller interpreter',lambda:c.guard('python-negative'))
        f.files[f.python]['identity'][1]+=1
        refusal('C09','logical identity changed','Python logical identity',lambda:c.guard('python-link'))
    with Fake() as f:
        c=f.ready();f.files[f.canonical]['raw']+=b'changed'
        refusal('C10','selected tool bytes','protected bytes/identity',lambda:c.guard('tool'))
    for mutation in ('extra','missing','symlink','order','package','bundle-order','length','blob','base64'):
        with Fake() as f:
            c=f.controller();c.approval_raw=APPROVAL;offered=deepcopy(f.authority['installation'])
            if mutation=='extra':f.add(f.m.INSTALLED/'unselected',b'x')
            elif mutation=='missing':del f.files[f.m.INSTALLED/'profile.json']
            elif mutation=='symlink':f.aliases[f.m.INSTALLED/'profile.json']=Path('/other')
            else:
                name='profile.json' if mutation in ('order','package') else 'bundle.json';value=json.loads(f.files[f.m.INSTALLED/name]['raw'])
                if mutation=='order':value['members'][0],value['members'][1]=value['members'][1],value['members'][0]
                elif mutation=='bundle-order':value['members'][0],value['members'][1]=value['members'][1],value['members'][0]
                elif mutation=='package':value['members'][0]['package']=int(value['members'][0]['package'])
                elif mutation=='length':value['members'][0]['source_b64']=''
                elif mutation=='blob':value['members'][0]['source_b64']='eA=='
                elif mutation=='base64':value['members'][0]['source_b64']='!!'
                f.add(f.m.INSTALLED/name,wire(value));offered['files'][name]=f.fact(f.m.INSTALLED/name)[0]
            if mutation=='symlink':
                # Fake inspect_file models strict non-symlink selected reads.
                f.files[f.m.INSTALLED/'profile.json']['identity'][-1]=stat.S_IFLNK|0o777
            case='C11' if mutation in ('extra','missing','symlink') else ('C12' if mutation in ('order','package') else 'C13')
            refusal(case,mutation,{'C11':'installation nodes' if mutation!='symlink' else 'nonregular','C12':'full data profile','C13':''}[case],lambda:c.installation(offered,json.loads(APPROVAL)))
    for fault,reason in [('reply','independent complete receiver W'),('request','independent receiver request')]:
        with Fake() as f:
            c=f.controller();c.prepare_output();f.reader_fault=fault
            refusal('C14','independent '+fault+' disagreement',reason,c.preflight)
            require(f.m.BASE not in f.dirs,'reader disagreement before case staging')
    for fault in ('existing','dangling'):
        with Fake() as f:
            if fault=='existing':f.directory(f.m.BASE)
            else:f.aliases[f.m.BASE]=Path('/missing-target')
            refusal('C15',fault+' base collision','fresh owned directory',f.ready)
    with Fake() as f:
        c=positive('C16','full fake preflight under022',f.ready)
        require(sum(r['kind']=='directory' for r in c.case_before.values())==9 and sum(r['kind']=='file' for r in c.case_before.values())==14,'complete case layout')
        require(all(stat.S_IMODE(r['identity'][-1])==(0o700 if r['kind']=='directory' else 0o600) for r in c.case_before.values()),'exact case modes')
        p=Path(DATA['INPUTS.json']['regular_files'][0]['path']);before=f.fact(p)
        refusal('C17','existing owned file','fresh exact owned file',lambda:c.own(p,b'overwrite'))
        require(f.fact(p)==before,'collision does not overwrite')
    for case,mutate in [('C18',lambda p:p['argv'].append('--changed')),('C19',None),('C20',None),('C21',lambda p:p['request'].update(source='/other.vive')),('C23',lambda p:p['argv'].__setitem__(1,'/other-bootstrap'))]:
        with Fake() as f:
            c=f.ready();p=c.report['planned'][0]
            positive(case,'unchanged adjacent registration',lambda:c.validate_actor(0,p))
            if mutate:mutate(p)
            refusal(case,'registered complete actor fault','closed actor order' if case=='C20' else 'immutable actor bytes',lambda:c.validate_actor(True if case=='C20' else 0,c.report['planned'][1] if case=='C19' else p))
    with Fake() as f:
        c=f.ready();offered=deepcopy(c.report['planned'][0]);c.report['planned'][0]['argv'].append('--report-only')
        refusal('C18','reported plan mutation with unchanged offered actor','reported plan mutated in place',lambda:c.validate_actor(0,offered))
    with Fake() as f:
        c=f.ready();p=Path(c.report['planned'][0]['request_path']);f.files[p]['raw']=b' '+f.files[p]['raw']
        refusal('C22','same parsed request changed bytes','protected bytes/identity',lambda:c.invoke(0,deepcopy(c.report['planned'][0])))
        require(f.transport_calls==0,'request failure before transport')
    faults=[('C24','whitespace',lambda r:setattr(r,'stdout',b' '+r.stdout),'canonical wire'),
            ('C25','overcap',lambda r:setattr(r,'stdout',b'x'*16400),'wire budget'),
            ('C26','complete-W nested change',lambda r:setattr(r,'stdout',wire({**json.loads(r.stdout),'unselected':True})),'canonical wire'),
            ('C27','bool rc',lambda r:setattr(r,'returncode',False),'exit/stderr'),
            ('C27','nonzero rc',lambda r:setattr(r,'returncode',1),'exit/stderr'),
            ('C27','stderr',lambda r:setattr(r,'stderr',b'failure'),'exit/stderr')]
    for case,label,mutate,reason in faults:
        with Fake() as f:
            c=f.ready();f.stream_fault=lambda i,r:mutate(r)
            refusal(case,label,reason,lambda:c.invoke(0,deepcopy(c.report['planned'][0])))
            require(c.report['workers_validated']==0 and c.report['worker_reported_queries']==0,'no facts/count after refusal')
            require((c.out/'workers/00/stdout.bin') in f.files and (c.out/'workers/00/stderr.bin') in f.files,'both complete streams retained')
            if case=='C25':require(len(f.files[c.out/'workers/00/stdout.bin']['raw'])==16400,'uncut overcap stream')
    with Fake() as f:
        c=f.ready();f.stream_fault=lambda i,r:setattr(r,'returncode',1) if i==2 else None
        try:c.run()
        except ValueError as error:c.failure('controller',error)
        c.failure('final-guard',ValueError('later guard'))
        require(c.report['workers_validated']==2 and c.report['first_failure']['stage']=='controller' and len(c.report['failures'])==2,'first failure and successful prefix')
        RESULTS.append(dict(case='C28',label='prefix and later failure',outcome='positive'))
    for label in ('extra','bytes','mode','identity','symlink','FIFO'):
        with Fake() as f:
            c=f.ready();p=Path(DATA['INPUTS.json']['regular_files'][0]['path'])
            if label=='extra':f.add(f.m.BASE/'unselected',b'x')
            elif label=='bytes':f.files[p]['raw']+=b'x'
            elif label=='mode':f.files[p]['identity'][-1]=stat.S_IFREG|0o644
            elif label=='identity':f.files[p]['identity'][1]+=1
            elif label=='symlink':f.files[p]['identity'][-1]=stat.S_IFLNK|0o777;f.aliases[p]=Path('/other')
            else:f.files[p]['identity'][-1]=stat.S_IFIFO|0o600
            refusal('C29',label,'' if label in ('FIFO','symlink') else ('positive case' if label=='extra' else 'protected bytes/identity'),lambda:c.guard('input'))
    with Fake() as f:
        c=f.ready();f.add(ROOT/'surface/tools/new_module.py',b'x')
        refusal('C30','namespace added module','namespace changed',lambda:c.guard('namespace'))
    with Fake() as f:
        c=f.ready();f.directory(ROOT/'surface/__pycache__');f.add(ROOT/'surface/__pycache__/unselected.pyc',b'x')
        refusal('C30','new cache membership','namespace changed',lambda:c.guard('cache'))
    with Fake() as f:
        c=f.ready();original=c.guard
        def final_fault(label):
            if label=='final':f.status=b' M changed\n'
            original(label)
        c.guard=final_fault
        try:c.run()
        except ValueError as error:c.failure('controller',error)
        require(c.report['workers_validated']==8 and c.report['status']=='failed-preserve-first','final guard cannot pass')
        RESULTS.append(dict(case='C31',label='all workers then final guard fault',outcome='positive'))
    with Fake() as f:
        c=f.ready();c.run();c.guard('finally')
        require(c.report['workers_completed']==c.report['workers_validated']==8 and c.report['worker_reported_queries']==16,'eight complete fake records')
        require(len(c.report['guards'])==21 and c.report['independent_inner_process_count'] is None and c.report['ordinary_host_provider_pair'] is False and c.report['child_attempts_predicted']==16,'21guard/count distinctions')
        require(len(c.registered)==8 and f.transport_calls==8 and len(c.report['files'])==30,'full14inputs+16streams')
        RESULTS.append(dict(case='C32',label='8actors/21guards independent predictions',outcome='positive'))
    for value in (True,None):
        with Fake() as f:
            c=f.controller();c.prepare_output();f.authority['live_stream_byte_cap']=value;raw=wire(f.authority)
            f.sources[f.m.ROOT_SELECTION['path']]=raw;f.m.ROOT_SELECTION.update(bytes=len(raw),blob=blob(raw));f.add(ROOT/f.m.ROOT_SELECTION['path'],raw)
            refusal('C33',repr(value),'no unqualified live stream-cap',c.preflight)
    with Fake() as f:
        c=f.controller();c.prepare_output();f.authority['transport_scope']='unknown stream scope';raw=wire(f.authority)
        f.sources[f.m.ROOT_SELECTION['path']]=raw;f.m.ROOT_SELECTION.update(bytes=len(raw),blob=blob(raw));f.add(ROOT/f.m.ROOT_SELECTION['path'],raw)
        refusal('C33','unknown trusted transport scope','closed trusted stream scope',c.preflight)
    with Fake() as f:
        with patch.dict(sys.modules,{'surface.unexpected':ModuleType('surface.unexpected')}):
            # Call the real function from the verified buffer, not our fake.
            defs={};exec(compile(ast.Module(body=[n for n in ast.parse(SOURCE).body if isinstance(n,ast.FunctionDef) and n.name=='load_reader'],type_ignores=[]),'<selected load_reader>','exec'),f.m.__dict__,defs)
            refusal('C34','preloaded Source binding','unexpected preloaded',lambda:defs['load_reader'](b'',b''))
    with Fake() as f:
        c=f.controller();f.sources[f.m.CONSUMER_SOURCE['path']]=b'wrong object'
        refusal('C35','known consumer wrong Git object','selected byte object',lambda:c.source(f.m.CONSUMER_SOURCE))
    startup_checks()
    with Fake() as f:
        c=f.controller();f.directory(c.out);p=c.out/'report.json';f.add(p,b'preserve-existing-report',stat.S_IFREG|0o640)
        before=deepcopy(f.files[p]);parser=NS(add_argument=lambda *a,**k:None,parse_args=lambda:NS())
        refusal('C38','direct unowned save refuses before open','output is not owned',lambda:f.actual_save(c))
        with patch.object(f.m,'Controller',lambda args:c),patch.object(f.m.argparse,'ArgumentParser',lambda **k:parser),patch.object(sys,'stderr',io.StringIO()) as stderr:
            refusal('C38','preexisting output remains unowned','qualification failed',f.m.main)
            require('first_failure' in stderr.getvalue(),'unowned first cause emitted')
        require(not c.output_created and not c.report['guards'] and f.files[p]==before and not f.events,'unowned output sentinel preserved; no save/final guard')
    with Fake() as f:
        c=f.ready();p=c.out/'stream.bin';c.own(p,b'stream');original=deepcopy(c.protected[p])
        c.report['files'][-1]['identity'][1]+=50
        require(c.protected[p]==original,'report mutation aliases protected expectation')
        positive('R37','report-only mutation does not corrupt guard',lambda:c.guard('unchanged-observation'))
        f.files[p]['identity'][1]+=50
        refusal('R37','substitution cannot reuse mutated report','protected bytes/identity',lambda:c.guard('substituted-observation'))


def startup_checks():
    # Execute the actual main control flow with a fake controller, parser args,
    # and fake journal only. No Controller.initialize/main live path is used.
    for failure in ('workers','first-save','none'):
        with Fake() as f:
            c=f.controller();require(not f.events,'constructor must not create output')
            if failure=='workers':f.mkdir_fault=c.out/'workers'
            if failure=='first-save':f.save_fault=True
            c.preflight=lambda:None;c.run=lambda:c.report.update(status='passed-eight-parser95df-positives')
            # Guard still records finally without performing live probes.
            c.guard=lambda label:c.report['guards'].append(label)
            parser=NS(add_argument=lambda *a,**k:None,parse_args=lambda:NS())
            with patch.object(f.m,'Controller',lambda args:c),patch.object(f.m.argparse,'ArgumentParser',lambda **k:parser),patch.object(sys,'stderr',io.StringIO()):
                if failure=='none':positive('R36','unchanged startup/main ordering',f.m.main)
                else:refusal('R36',failure+' failure journal','qualification failed',f.m.main)
            require(c.report['guards']==['finally'],'startup always reaches guarded finally')
            require(c.output_created,'authorized output was created')
            if failure!='none':require(c.report['first_failure']['stage']=='controller' and c.report['first_failure']['type']=='OSError','first startup failure preserved in memory')
            if failure=='workers':require(f.events.index(('save','preparing'))<next(i for i,r in enumerate(f.events) if r[:2]==('mkdir',str(c.out/'workers'))),'initial journal before workers mkdir')


def main():
    run_checks()
    expected={'C%02d'%i for i in range(1,36)}|{'R36','R37','C38'}
    require({r['case'] for r in RESULTS}==expected,'all38 planned control IDs accounted')
    require(not any(GUARDS.values()),'unexpected real effects')
    result=dict(schema='parser-positive-controller-pure-checks/1',source=dict(bytes=SOURCE_BYTES,blob=SOURCE_BLOB),
        mode=int(sys.flags.optimize),controls=38,observations=len(RESULTS),unimplemented=[],cases=RESULTS,guards=GUARDS,
        fake_effects_only=True,actual_workers=0,actual_queries=0,actual_staged_inputs=0,
        limits='Exact selected controller code under inert fake file/Git/reader/transport observations. No production consumer/helper/Source code loaded, no live initialization. Filesystem races, real process/OS behavior and live Source/public authority remain unqualified.')
    print(json.dumps(result,indent=2,allow_nan=False))


if __name__=='__main__':
    sys.addaudithook(audit)
    main()
