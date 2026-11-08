# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Closed eight-positive controller draft; external live/reader slots UNBOUND."""
import argparse
import base64
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import signal
import stat
import subprocess
import sys
import types

sys.dont_write_bytecode = True
ROOT = Path('/home/shahzad/~~/vive')
HERE = 'surface/tests/context/scope-origins/captured/parser95df/positives/'
PACKET = '6c07d8ae2befb3b9751acb82978f27c30764f22d'
ROOT_SELECTION = {'git': '9fbfa2b201777cf0fe14e3362458737677cad73a', 'path': 'surface/tests/context/scope-origins/captured/parser95df/positives/execution-selection.json', 'bytes': 4661, 'blob': '789f20eeea636b6e5b851d0fa2feb9869563254a'}
READER_SOURCE = {'git': 'ca031fe06ea339c87f42d0643595a35b04a3d995', 'path': 'surface/tests/context/scope-origins/captured/parser95df/positives/reader.py', 'bytes': 8051, 'blob': 'd06e3f47bef219997301d5ac1ef3bb699f1474a9'}
CONSUMER_SOURCE = {'git': '2b1c6898e07a044fd93dc64ef34be2336d3194f0', 'path': 'surface/tools/custody_observation.py', 'bytes': 10783, 'blob': 'f49cd696b80ec863b743909f67a93792ae993355'}
MANIFEST = dict(git=PACKET,path=HERE+'MANIFEST.json',bytes=1133,blob='dd831c35f40f615dda45b4826a40c45ad7c44016')
APPROVAL = dict(git='3137b7300f52f69458f502fbaa36168aa303bb16',path='surface/tests/context/scope-origins/captured/parser95df/approval.json',bytes=15882,blob='b986224d996956bfdb54d78f4b0e4f695f54675c')
PROCESS = dict(git='fb8bf7aebac174bc1d93c6fa748238e9a820ce58',path='surface/tests/cross_layer/linux_processes.py',bytes=4686,blob='ac4b2db41d7bb290bc9c78144357560458f64e59')
OS_APPROVAL = dict(git='9f0965290b976fcf078c164bea7a1db35812a1ff',path='surface/tests/cross_layer/process-smoke/approval.json',bytes=2076,blob='f3b1d26cf8ffc257fed68ca4a40b4d8d8edf37c7')
COMPILER_GIT = 'ba0f27482f8a913a232a682c556bafc95e1cc716'
COMPILER_TREE = '95dfcdef654854ec5b7406f95e0b26ee51913896'
BASE = Path('/tmp/vive-parser95df-positive-20261108-01')
INSTALLED = Path('/tmp/vive-parser95df-encoding-20261108-01/installation')
OUTPUT = Path('/tmp/vive-parser95df-positive-run-20261108-01')
INSTALLATION = '865b5e815c8650e2206e69eae7a3e871f8c7dc37'
ENV = dict(PATH='/usr/sbin:/usr/bin:/bin',LC_ALL='C.UTF-8',TZ='UTC')
STREAM_SCOPE = 'fixed trusted bootstrap16KiB emission and postcollection full-wire cap; no live hostile-stream memory ceiling'


def need(value, reason):
    if not value: raise ValueError(reason)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def frame(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode('utf-8')+b'\n'


def same(actual, expected, reason):
    need(type(actual) is type(expected),reason)
    need(actual==expected if type(expected) is bytes else frame(actual)==frame(expected),reason)


def strict(raw):
    def pairs(rows):
        result={}
        for key,value in rows:need(key not in result,'duplicate JSON key');result[key]=value
        return result
    def refuse(_):raise ValueError('integer JSON required')
    return json.loads(raw.decode('utf-8'),object_pairs_hook=pairs,parse_float=refuse,parse_constant=refuse)


def identity(info):
    return [info.st_dev,info.st_ino,info.st_size,info.st_mtime_ns,info.st_ctime_ns,info.st_mode]


def inspect_file(path, retain=False):
    need(path.is_absolute() and path==path.resolve(strict=True) and not path.is_symlink(),'canonical regular selected file')
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_CLOEXEC|os.O_NONBLOCK|os.O_NOFOLLOW),'rb') as stream:
        info=os.fstat(stream.fileno());need(stat.S_ISREG(info.st_mode),'nonregular selected file')
        digest=hashlib.sha1(b'blob '+str(info.st_size).encode()+b'\0');total=0;chunks=[]
        while chunk:=stream.read(1024*1024):
            total+=len(chunk);digest.update(chunk)
            if retain:chunks.append(chunk)
        need(identity(info)==identity(os.fstat(stream.fileno()))==identity(path.lstat())
             and total==info.st_size and path==path.resolve(strict=True),'selected file changed during read')
    return dict(bytes=total,blob=digest.hexdigest(),identity=identity(info)),b''.join(chunks) if retain else None


def exact(fact, expected):
    need(type(expected['bytes']) is int and fact['bytes']==expected['bytes'] and fact['blob']==expected['blob'],'selected byte object differs')


def tree_stamp(root, *, case=False):
    if not root.exists():need(not root.is_symlink(),'dangling namespace');return None
    result={}
    for path in [root,*sorted(root.rglob('*'))]:
        need(not path.is_symlink(),'unexpected namespace/input alias');info=path.lstat()
        if stat.S_ISDIR(info.st_mode):
            row=dict(kind='directory',identity=identity(info),names=sorted(p.name for p in path.iterdir()))
        else:
            fact,_=inspect_file(path);row=dict(kind='file',**fact)
        if case:
            need(info.st_uid==os.geteuid() and stat.S_IMODE(info.st_mode)==(0o700 if row['kind']=='directory' else 0o600),'owned input modes')
            if row['kind']=='file':need(info.st_nlink==1,'owned input hardlink')
        result[str(path)]=row
    return result


def selected():
    for row,name in ((ROOT_SELECTION,'live'),(READER_SOURCE,'reader'),(CONSUMER_SOURCE,'pure consumer')):
        need(type(row) is dict and set(row)=={'git','path','bytes','blob'},'Root '+name+' source selection pending')
        need(all(type(row[k]) is str and row[k] for k in ('git','path','blob'))
             and len(row['git'])==len(row['blob'])==40 and set(row['git']+row['blob'])<=set('0123456789abcdef')
             and type(row['bytes']) is int and row['bytes']>0,'closed Root source selector')
        need(not Path(row['path']).is_absolute() and '..' not in Path(row['path']).parts,'relative selected source path')
    return deepcopy(ROOT_SELECTION)


def initialize():
    need(sys.platform=='linux' and sys.implementation.name=='cpython' and tuple(sys.version_info[:3])==(3,12,7),'reviewed Linux CPython3.12.7')
    need((sys.flags.isolated,sys.flags.no_site,sys.flags.dont_write_bytecode)==(1,1,1),'isolated no-site no-pyc controller')
    # Reviewed CPython/Linux reset clears inherited SA_NOCLDWAIT. No other
    # reaper, concurrent signal mutation or escaped pipe holder is supported.
    signal.signal(signal.SIGCHLD,signal.SIG_DFL)


def load(path, raw, name):
    need(name not in sys.modules,'fresh known module')
    module=types.ModuleType(name);module.__file__=str(path);sys.modules[name]=module
    exec(compile(raw,str(path),'exec',dont_inherit=True),module.__dict__)
    return module


def load_reader(reader_raw, consumer_raw):
    need(not any(n=='surface' or n.startswith('surface.') for n in sys.modules),'unexpected preloaded Surface/pure-consumer binding')
    surface=types.ModuleType('surface');surface.__path__=[]
    tools=types.ModuleType('surface.tools');tools.__path__=[]
    surface.tools=tools;sys.modules['surface']=surface;sys.modules['surface.tools']=tools
    consumer=load(ROOT/CONSUMER_SOURCE['path'],consumer_raw,'surface.tools.custody_observation')
    tools.custody_observation=consumer
    reader=load(ROOT/READER_SOURCE['path'],reader_raw,'_parser_positive_reader')
    return reader,{name:sys.modules[name] for name in ('surface','surface.tools','surface.tools.custody_observation','_parser_positive_reader')}


def fresh_directory(path):
    need(path==path.resolve() and path.parent.is_dir() and not os.path.lexists(path),'fresh owned directory')
    os.mkdir(path,0o700);first=path.lstat()
    need(stat.S_ISDIR(first.st_mode) and first.st_uid==os.geteuid(),'created owned directory')
    # Only this newly created node is chmodded; never an unknown parent.
    path.chmod(0o700);now=path.lstat()
    need((first.st_dev,first.st_ino)==(now.st_dev,now.st_ino) and stat.S_IMODE(now.st_mode)==0o700,'created directory substituted')


class Controller:
    def __init__(self,args):
        selected();initialize()  # Both selections required before any effects.
        need(args.root==ROOT and ROOT==ROOT.resolve(strict=True),'fixed repository')
        self.head=args.source_revision
        need(type(self.head) is str and len(self.head)==40 and set(self.head)<=set('0123456789abcdef'),'external full producing HEAD')
        self.out=args.artifacts.absolute()
        need(self.out==OUTPUT and self.out==self.out.resolve(),'fixed fresh trial output')
        self.output_created=False
        self.protected={};self.external={};self.registered=();self.expected_wires=()
        self.report=dict(schema='parser95df-eight-positive-controller/1',status='preparing',source_revision=self.head,
            inputs=[],files=[],actors=[],planned=[],guards=[],failures=[],first_failure=None,
            planned_workers=8,workers_completed=0,workers_validated=0,worker_reported_queries=0,
            source_checks_predicted=8,snapshot_invocations_predicted=16,child_attempts_predicted=16,
            independent_inner_process_count=None,ordinary_host_provider_pair=False,
            modes={str(m):dict(completed=0,validated=0,reported_queries=0) for m in (0,1)},
            live_stream_byte_cap=False,transport_scope=STREAM_SCOPE,
            limits='Finite captured Source/bridge observations only; source-reported queries are not independent child telemetry. No generated Core/native admission, public custody, cost or general producer qualification.')

    def prepare_output(self):
        # Called inside main's guarded phase. Report state exists before writes.
        fresh_directory(self.out);self.output_created=True
        self.save()
        fresh_directory(self.out/'workers')

    def save(self):
        need(self.output_created,'report output is not owned')
        pending=self.out/'report.tmp'
        with pending.open('xb') as stream:stream.write(json.dumps(self.report,indent=2,allow_nan=False).encode()+b'\n')
        pending.replace(self.out/'report.json')

    def failure(self,stage,error):
        row=dict(stage=stage,type=type(error).__name__,message=str(error))
        if self.report['first_failure'] is None:self.report['first_failure']=deepcopy(row)
        self.report['failures'].append(row);self.report['status']='failed-preserve-first'
        if not self.output_created:
            sys.stderr.write(json.dumps(dict(first_failure=self.report['first_failure'],
                report_output_owned=False),sort_keys=True)+'\n')
        else:
            try:self.save()
            except BaseException as write_error:
                # Best effort: stderr retains the original cause when the owned
                # output cannot be written. No crash-durability claim follows.
                sys.stderr.write(json.dumps(dict(first_failure=self.report['first_failure'],
                    report_write_error=type(write_error).__name__),sort_keys=True)+'\n')

    def git(self,*args):
        result=subprocess.run(['/usr/bin/git',*args],cwd=ROOT,capture_output=True,timeout=60)
        need(type(result.returncode) is int and result.returncode==0 and result.stderr==b'','read-only Git failed')
        return result.stdout

    def protect(self,path,expected=None,retain=False):
        stamp,raw=inspect_file(path,retain)
        if expected is not None:exact(stamp,expected)
        self.protected[path]=stamp;return raw

    def source(self,row):
        need(type(row) is dict and set(row)=={'git','path','bytes','blob'},'closed Git source row')
        raw=self.git('show',row['git']+':'+row['path']);exact(dict(bytes=len(raw),blob=blob(raw)),row)
        same(self.protect(ROOT/row['path'],row,True),raw,'working source differs from fixed object')
        self.report['inputs'].append(deepcopy(row));self.save();return raw

    def external_file(self,row,path,expected=None):
        need(type(row) is dict and set(row)=={'path','bytes','blob','identity'} and row['path']==str(path),'closed external file fact')
        fact,_=inspect_file(path)
        exact(fact,row)
        if expected is not None:exact(fact,expected)
        same(fact['identity'],row['identity'],'fresh external identity')
        self.external[path]=fact

    def namespace(self):
        return {name:tree_stamp(ROOT/name) for name in ('surface/compiler','surface/tools','surface/__pycache__')}

    def guard(self,label):
        same(self.git('rev-parse','HEAD').decode().strip(),self.head,'HEAD changed')
        same(self.git('status','--porcelain','--untracked-files=all'),b'','complete index/worktree/untracked changed')
        for path,expected in {**self.protected,**self.external}.items():same(inspect_file(path)[0],expected,'protected bytes/identity changed: '+str(path))
        if hasattr(self,'namespace_before'):same(self.namespace(),self.namespace_before,'current source/cache namespace changed')
        if hasattr(self,'installation_before'):same(tree_stamp(INSTALLED),self.installation_before,'data installation changed')
        if hasattr(self,'reader_modules'):
            need({n for n in sys.modules if n=='surface' or n.startswith('surface.')}=={'surface','surface.tools','surface.tools.custody_observation'}
                 and all(sys.modules.get(n) is module for n,module in self.reader_modules.items()),'known pure reader/consumer module association changed')
        if hasattr(self,'interpreter'):
            row=self.interpreter;logical=Path(row['invocation']);target=Path(row['canonical'])
            same(identity(logical.lstat()),row['logical_identity'],'Python logical identity')
            need(logical.resolve(strict=True)==target and os.access(logical,os.X_OK),'worker interpreter association')
            need(str(Path(sys.executable).absolute())==row['invocation'] and Path(sys.executable).resolve(strict=True)==target,'actual controller interpreter association')
        if hasattr(self,'case_before'):
            current=tree_stamp(BASE,case=True);self.report['final_case_state']=current
            same(current,self.case_before,'positive case inputs/membership changed')
        self.report['guards'].append(label);self.save()

    def own(self,path,raw):
        need(type(raw) is bytes and path==path.resolve() and path.parent.is_dir()
             and (path.is_relative_to(self.out) or path.is_relative_to(BASE)) and not os.path.lexists(path),'fresh exact owned file')
        with os.fdopen(os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_CLOEXEC|os.O_NOFOLLOW,0o600),'wb') as stream:
            os.fchmod(stream.fileno(),0o600);stream.write(raw)
        fact,actual=inspect_file(path,True);same(actual,raw,'owned bytes differ')
        self.protected[path]=deepcopy(fact);self.report['files'].append(dict(path=str(path),**deepcopy(fact)));self.save()

    def installation(self,offered,approval):
        need(set(offered)=={'directory','directory_identity','files'} and offered['directory']==str(INSTALLED),'fixed data installation')
        need(INSTALLED==INSTALLED.resolve(strict=True) and not INSTALLED.is_symlink(),'canonical data installation')
        same(identity(INSTALLED.lstat()),offered['directory_identity'],'selected installation directory')
        names={'approval.json','profile.json','bundle.json','manifest.json','captured_loader.py'}
        need(set(offered['files'])==names and {p.name for p in INSTALLED.iterdir()}==names,'exact five installation nodes/rows')
        raw={}
        for name,row in offered['files'].items():
            need(set(row)=={'bytes','blob','identity'},'closed installed file fact')
            raw[name]=self.protect(INSTALLED/name,row,True);same(self.protected[INSTALLED/name],row,'fresh installed identity')
        same(raw['approval.json'],self.approval_raw,'exact selected approval bytes')
        profile=dict(schema='vive-captured-profile/1',namespaces=approval['namespaces'],entrypoint=approval['entrypoint'],members=[dict(module=r['module'],path=r['logical'],package=r['package'],blob=r['blob']) for r in approval['members']])
        same(strict(raw['profile.json']),profile,'full data profile')
        need(blob(json.dumps(profile,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode('ascii'))==INSTALLATION,'known data identity')
        bundle=strict(raw['bundle.json']);need(set(bundle)=={'schema','members'} and bundle['schema']=='vive-captured-bundle/1','complete bundle envelope')
        need(type(bundle['members']) is list and len(bundle['members'])==43,'complete bundle43')
        for actual,expected in zip(bundle['members'],approval['members']):
            need(set(actual)=={'module','source_b64'} and actual['module']==expected['module'] and type(actual['source_b64']) is str,'bundle source/order')
            decoded=base64.b64decode(actual['source_b64'],validate=True);exact(dict(bytes=len(decoded),blob=blob(decoded)),expected)
        metadata=dict(profile_name=approval['profile_name'],installation=INSTALLATION,approval_git=APPROVAL['git'],approval_path=APPROVAL['path'],approval_blob=APPROVAL['blob'],compiler_revision=COMPILER_GIT,bootstrap_blob=approval['bootstrap']['blob'],member_count=43,source_bytes=493674,members=approval['members'])
        same(strict(raw['manifest.json']),metadata,'complete installed metadata')
        exact(dict(bytes=len(raw['captured_loader.py']),blob=blob(raw['captured_loader.py'])),approval['bootstrap'])
        self.installation_before=tree_stamp(INSTALLED)

    def preflight(self):
        need(Path(__file__).resolve()==ROOT/HERE/'check.py','promote reviewed controller before live use')
        self.guard('initial')
        same(self.git('rev-parse',COMPILER_GIT+':surface/compiler').decode().strip(),COMPILER_TREE,'fixed compiler anchor')
        same(self.git('rev-parse',self.head+':surface/compiler').decode().strip(),COMPILER_TREE,'current compiler correspondence')
        same(self.protect(ROOT/HERE/'check.py',retain=True),self.git('show',self.head+':'+HERE+'check.py'),'actual committed controller')
        authority=strict(self.source(selected()))
        need(set(authority)=={'schema','artifacts','case_root','packet','reader','consumer','process_approval','interpreter','git_tool','query','installation','namespace_blob','worker_cwd','worker_environment','live_stream_byte_cap','transport_scope'},'closed Root live record')
        same(authority['schema'],'Root-parser95df-positive-execution/1','live record schema')
        same([authority['artifacts'],authority['case_root'],authority['packet']],[str(self.out),str(BASE),MANIFEST],'selected output/data roots')
        same(authority['reader'],READER_SOURCE,'fixed reader source');same(authority['process_approval'],OS_APPROVAL,'fixed process approval')
        same(authority['consumer'],CONSUMER_SOURCE,'known pure consumer source')
        need(authority['live_stream_byte_cap'] is False,'no unqualified live stream-cap claim')
        same(authority['transport_scope'],STREAM_SCOPE,'closed trusted stream scope')
        same(authority['worker_environment'],ENV,'fixed worker environment');same(authority['worker_cwd'],str(ROOT),'fixed worker cwd')
        manifest=strict(self.source(MANIFEST));names={'ACTORS.json','DEPENDENCY-BASE.json','HEADERS.json','INPUTS.json','ORIGINAL-POSITIVES.json','PROVIDER-INTERFACE.json','SOURCE-SELECTION.json'}
        need({r['path'] for r in manifest['files']}==names and len(manifest['files'])==7,'complete unique seven-file packet')
        self.data={r['path']:strict(self.source(dict(git=PACKET,path=HERE+r['path'],bytes=r['bytes'],blob=r['blob']))) for r in manifest['files']}
        self.approval_raw=self.source(APPROVAL);approval=strict(self.approval_raw)
        self.interpreter=authority['interpreter'];python=self.interpreter
        need(set(python)=={'invocation','canonical','bytes','blob','identity','logical_identity'},'closed interpreter selection')
        self.external_file({k:python[k] for k in ('bytes','blob','identity')}|dict(path=python['canonical']),Path(python['canonical']))
        self.external_file(authority['git_tool'],Path('/usr/bin/git'))
        expected_query=self.data['DEPENDENCY-BASE.json']['base']['query']
        need(set(authority['query'])=={'artifact','owner'},'closed historical query pair')
        self.external_file(authority['query']['artifact'],Path(expected_query['requested_artifact']),dict(bytes=37839408,blob='720751b17e2af30bb204c480952f007eec9962aa'))
        self.external_file(authority['query']['owner'],Path(expected_query['requested_build_record']),dict(bytes=106884,blob='94f750fb6cdd88930206e962e282fb6b2fd83474'))
        self.installation(authority['installation'],approval)
        process_raw=self.source(PROCESS);os_approval=strict(self.source(OS_APPROVAL));same(os_approval['helper'],PROCESS,'approved owned-process helper')
        self.namespace_before=self.namespace();same(blob(frame(self.namespace_before)[:-1]),authority['namespace_blob'],'externally selected namespace')
        reader_raw=self.source(READER_SOURCE);consumer_raw=self.source(CONSUMER_SOURCE)
        reader_module,self.reader_modules=load_reader(reader_raw,consumer_raw)
        self.reader=reader_module.Reader(ROOT)  # Explicit pure pre-guard setup.
        self.report['parent_known_code_setup']=['verified pure custody_observation','verified fixture Reader','verified Linux owned-process transport']
        self.process=load(ROOT/PROCESS['path'],process_raw,'_parser_positive_process')
        specs=[];wires=[];facts={r['id']:r for r in self.data['ORIGINAL-POSITIVES.json']['records']}
        for index,literal in enumerate(self.data['ACTORS.json']['actors']):
            need(index==literal['index'] and type(literal['mode']) is int and literal['mode']==index//4,'eight literal order/modes')
            request=deepcopy(literal['request']);same(self.reader.expected_request(literal['id']),request,'independent receiver request')
            result={**deepcopy(self.data['DEPENDENCY-BASE.json']['result_base']),'facts':deepcopy(facts[literal['manual_id']]['expected_facts']),'dependencies':{**deepcopy(self.data['DEPENDENCY-BASE.json']['base']),**deepcopy(literal['dependency_values'])}}
            expected={**deepcopy(self.data['HEADERS.json']['by_mode'][str(literal['mode'])]),'result':result}
            same(self.reader.expected_reply(literal['id']),expected,'independent complete receiver W')
            for value,key in ((request,'expected_request_framing'),(expected,'expected_reply_framing')):
                wire=frame(value);known=literal[key];need(len(wire)==known['bytes'] and blob(wire)==known['blob'] and hashlib.sha256(wire).hexdigest()==known['sha256'],'manual complete framing object')
            specs.append(dict(index=index,id=literal['id'],mode=literal['mode'],request=request,request_path=literal['request_path'],argv=[python['invocation'],*literal['launch_template']['fixed_tail']],cwd=str(ROOT),environment=deepcopy(ENV),timeout=600))
            wires.append(frame(expected))
        need(len(specs)==8,'exact eight actors');self.registered=tuple(frame(spec) for spec in specs);self.expected_wires=tuple(wires)
        self.report['planned']=[strict(raw) for raw in self.registered];self.guard('before-staging')
        fresh_directory(BASE)
        for mode in (0,1):
            parent=BASE/('m'+str(mode));fresh_directory(parent)
            for name in ('sources','providers','requests'):fresh_directory(parent/name)
        sources={s['id']:s['source_utf8'] for s in self.data['ORIGINAL-POSITIVES.json']['sources']}
        for row in self.data['INPUTS.json']['regular_files']:
            if row['kind']=='Source':raw=sources[row['text_reference']['source_id']].encode('utf-8')
            elif row['kind']=='Core-provider':raw=self.data['INPUTS.json']['provider_utf8'].encode('utf-8')
            else:raw=frame(next(spec['request'] for spec in specs if spec['id']==row['actor_reference']))
            exact(dict(bytes=len(raw),blob=blob(raw)),row);self.own(Path(row['path']),raw)
        self.case_before=tree_stamp(BASE,case=True)
        need(len(self.case_before)==23 and len(self.data['INPUTS.json']['regular_files'])==14,'nine directories and fourteen regular inputs')
        self.report.update(initial_case_state=deepcopy(self.case_before),status='ready');self.guard('before-first-worker')

    def validate_actor(self,index,spec):
        need(type(index) is int and 0<=index<8 and len(self.report['actors'])==index,'closed actor order')
        same(frame(spec),self.registered[index],'actual immutable actor bytes')
        same(frame(self.report['planned'][index]),self.registered[index],'reported plan mutated in place')

    def invoke(self,index,spec):
        self.validate_actor(index,spec);self.guard('before:'+str(index))
        row=deepcopy(spec);row.update(outcome='attempted',validated=False);self.report['actors'].append(row);self.save()
        directory=self.out/'workers'/f'{index:02}';fresh_directory(directory)
        try:result=self.process.run_process(spec['argv'],cwd=spec['cwd'],env=spec['environment'],timeout=spec['timeout'],binary=True)
        except BaseException as error:
            row['outcome']=type(error).__name__
            for channel in ('stdout','stderr'):
                raw=getattr(error,channel,b'')
                if raw is None:raw=b''
                if type(raw) is bytes:self.own(directory/(channel+'.bin'),raw)
                else:row[channel+'_unexpected_type']=type(raw).__name__
            self.save();raise
        for channel in ('stdout','stderr'):
            raw=getattr(result,channel);need(type(raw) is bytes,'binary transport streams');self.own(directory/(channel+'.bin'),raw)
        row.update(outcome='completed',returncode=result.returncode,actual_stdout_bytes=len(result.stdout),actual_stdout_blob=blob(result.stdout),actual_stdout_sha256=hashlib.sha256(result.stdout).hexdigest(),canonical_bootstrap_match=result.stdout==self.expected_wires[index])
        self.report['workers_completed']+=1;mode=self.report['modes'][str(spec['mode'])];mode['completed']+=1;self.save();self.guard('after:'+str(index))
        need(type(result.returncode) is int and result.returncode==0 and result.stderr==b'','positive worker exit/stderr')
        need(len(result.stdout)<=16384,'postcollection wire budget; raw retained')
        need(row['canonical_bootstrap_match'],'frozen bootstrap canonical wire differs; raw retained')
        facts=self.reader.receive(spec['id'],sent_request=spec['request'],returncode=result.returncode,stdout=result.stdout,stderr=result.stderr)
        actual=strict(result.stdout);same(facts,actual['result']['facts'],'full admitted focused facts')
        same(frame(spec),self.registered[index],'reader changed selected request/spec')
        count=actual['result']['dependencies']['query']['checked_queries'];need(type(count) is int and count==2,'actual worker-reported query field')
        row.update(validated=True,facts_blob=blob(frame(facts)[:-1]));self.report['workers_validated']+=1;self.report['worker_reported_queries']+=count;mode['validated']+=1;mode['reported_queries']+=count;self.save()

    def run(self):
        for index,raw in enumerate(self.registered):self.invoke(index,strict(raw))
        same([self.report[k] for k in ('workers_completed','workers_validated','worker_reported_queries')],[8,8,16],'complete positive cohort')
        same(self.report['modes'],{str(m):dict(completed=4,validated=4,reported_queries=8) for m in (0,1)},'complete mode cohorts')
        self.guard('final');self.report['status']='passed-eight-parser95df-positives';self.save()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('root','artifacts'):parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--source-revision',required=True);controller=Controller(parser.parse_args())
    try:controller.prepare_output();controller.preflight();controller.run()
    except BaseException as error:controller.failure('controller',error)
    finally:
        if controller.output_created:
            try:controller.guard('finally')
            except BaseException as error:controller.failure('final-guard',error)
    need(controller.report['status']=='passed-eight-parser95df-positives' and not controller.report['failures'],'qualification failed; retain first records')


if __name__=='__main__':main()
