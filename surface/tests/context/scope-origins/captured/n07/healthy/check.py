# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Four unchanged N07 healthy workers with a fixed Root execution selection."""
import argparse
import base64
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import signal
import stat
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT_SELECTION = {'git': 'bc7c5c9d8a2efe4c4a32ba1e24e1361d047e7e81', 'path': 'surface/tests/context/scope-origins/captured/n07/healthy/execution-selection.json', 'bytes': 3910, 'blob': '1769fef0fc36fdcc8b06748b3b7724a54eb29b76'}
PARENT_REVISION = '57a06d2ccf5917d0ee215983d14866453bd901f3'
PARENT_COMPILER_TREE = '95dfcdef654854ec5b7406f95e0b26ee51913896'
ROOT = Path('/home/shahzad/~~/vive')
PUBLIC = 'surface/tests/context/scope-origins/captured/'
HERE = PUBLIC + 'n07/healthy/'
CASE_ROOT = Path('/tmp/vive-origin-n07-healthy-20261107-01')
INSTALLATION = '622f67a3d9ad2bbf0f78f991c9ff9ee428f93f75'
INSTALLED = ROOT / '.local/object-model-research/scoped-origin-positive-01/installation'
MANUAL = dict(git='c8e067359d506daec5dd9a626baf6a98079b419a',path=HERE+'MANIFEST.json',bytes=2028,blob='f2c32253f3c453a2ab083f523594149e558bba43')
READER = dict(git='1ca3c41ed9c8f5aea5f9dc9765c088eb78212f4e',path=HERE+'reader.py',bytes=4851,blob='4ee0261f29ff5d0f6ad84a90c541b72760c5916e')
RUNTIME = dict(git='91018afd83d47c70610454e6e961c6d5bd267aed',path=PUBLIC+'runtime-selection.json',bytes=4857,blob='e075bb250e9d4d690d1dba2461a3d4c7704c2039')
APPROVAL = dict(git='29ceb84e8f7352fdcfb1dfd5069b660d1dec589c',path=PUBLIC+'approval.json',bytes=15970,blob='86beba47be8d0527f4b827c1cded92b6558d9323')
RECIPE = dict(git='cac427124d108c63186d4c3981f0f89092243b56',path=PUBLIC+'installation.py',bytes=7224,blob='0ff601574828a3aaf14887a51ef868c205c5826f')
PROCESS = dict(git='fb8bf7aebac174bc1d93c6fa748238e9a820ce58',path='surface/tests/cross_layer/linux_processes.py',bytes=4686,blob='ac4b2db41d7bb290bc9c78144357560458f64e59')
OS_APPROVAL = dict(git='9f0965290b976fcf078c164bea7a1db35812a1ff',path='surface/tests/cross_layer/process-smoke/approval.json',bytes=2076,blob='f3b1d26cf8ffc257fed68ca4a40b4d8d8edf37c7')
SOURCE = dict(git='5b051a1dd0f4b2449f3d8d96a524a2aabed07001',path='surface/tests/context/scope-origins/before.vive',bytes=773,blob='37b0feab81b919c1cc545c903c25c3dfe1d0cb08')
PROVIDER = dict(git='7a9aa1b858579e54110695b1252e3bf868365551',path='surface/tests/resources/count-iteration/preserved/provider.vive',bytes=1091,blob='aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614')

def require(value, message):
    if not value:
        raise ValueError(message)

def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()

def request_bytes(value):
    # Deliberately preserve float11.0 and Boolean request fields.
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8') + b'\n'

def identity(value):
    return [value.st_dev, value.st_ino, value.st_size, value.st_mtime_ns, value.st_ctime_ns, value.st_mode]

def inspect_file(path, *, retain=False):
    """Canonical regular-file bytes and identity, without following a late FIFO."""
    require(path.is_absolute() and path == path.resolve(strict=True) and not path.is_symlink(),
            'redirected input: ' + str(path))
    flags = os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK | getattr(os, 'O_NOFOLLOW', 0)
    fd = os.open(path, flags)
    with os.fdopen(fd, 'rb') as stream:
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode), 'nonregular input: ' + str(path))
        digest = hashlib.sha1(b'blob ' + str(before.st_size).encode('ascii') + b'\0')
        total, chunks = 0, []
        while chunk := stream.read(1024 * 1024):
            digest.update(chunk); total += len(chunk)
            if retain:
                chunks.append(chunk)
        require(identity(os.fstat(stream.fileno())) == identity(before)
                and identity(path.stat()) == identity(before) and total == before.st_size
                and path == path.resolve(strict=True) and not path.is_symlink(), 'input changed during read')
    return dict(bytes=total, blob=digest.hexdigest(), identity=identity(before)), b''.join(chunks) if retain else None

def exact(record, selected):
    require(type(selected['bytes']) is int and record['bytes'] == selected['bytes']
            and record['blob'] == selected['blob'], 'selected object differs')

def tree_stamp(directory):
    if not directory.exists():
        require(not directory.is_symlink(), 'dangling namespace/corpus link')
        return None
    result = {}
    for path in [directory, *sorted(directory.rglob('*'))]:
        require(not path.is_symlink(), 'namespace/corpus symlink: ' + str(path))
        row = path.lstat()
        if stat.S_ISDIR(row.st_mode):
            result[str(path)] = dict(kind='directory', identity=identity(row))
        else:
            stamp, _ = inspect_file(path)
            result[str(path)] = dict(kind='file', **stamp)
    return result

def load(path, raw, name):
    require(name not in sys.modules, 'reused observer module')
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    exec(compile(raw, str(path), 'exec', dont_inherit=True), module.__dict__)
    return module

def same(actual, expected, reason):
    require(request_bytes(actual) == request_bytes(expected), reason)

def initialize_sigchld():
    require(sys.platform == 'linux' and sys.implementation.name == 'cpython'
            and tuple(sys.version_info[:3]) == (3, 12, 7), 'reviewed Linux CPython3.12.7 required')
    signal.signal(signal.SIGCHLD, signal.SIG_DFL)

def running_python_association(logical, selected_target):
    logical = Path(logical)
    require(logical.is_absolute() and logical.resolve(strict=True) == selected_target,
            'running controller Python image differs')
    return dict(logical=str(logical), canonical=str(selected_target),
                logical_identity=identity(logical.lstat()))

def selected():
    require(ROOT_SELECTION is not None, 'Root execution selection pending')
    require(type(ROOT_SELECTION) is dict and set(ROOT_SELECTION)=={'git','path','bytes','blob'}, 'closed Root selector')
    return deepcopy(ROOT_SELECTION)


def fixed_actor(index):
    require(type(index) is int and 0 <= index < 4, 'four-worker bound')
    state, mode = ('A','B')[index//2], index%2
    case = CASE_ROOT/state; request_path = case/'requests'/('mode-'+str(mode)+'.json')
    request = dict(schema='internal-captured-bridge-request/1',source=str(case/'pair/source.vive'),
        provider=str(case/'providers/reader.vive'),artifact=str(ROOT/'docs/research/results/surface-custody-context/sealed-query/normal/inputs/declarations.elf'),
        build_record=str(ROOT/'docs/research/results/surface-custody-context/integration/core-integration-private-groups/query-build-record.json'),
        selection=dict(function=3,function_span=[11,1,11,7],statement=0,head_span=[12,3,12,8]))
    return dict(index=index,id='healthy-'+state+'/mode-'+str(mode),state=state,mode=mode,
        request=request,request_path=str(request_path),argv=['/usr/sbin/python3','-I','-S','-B',*(['-O'] if mode else []),
            str(INSTALLED/'captured_loader.py'),str(INSTALLED/'profile.json'),str(INSTALLED/'bundle.json'),str(request_path)],
        cwd=str(ROOT),environment={'PATH':'/usr/sbin:/usr/bin:/bin','LC_ALL':'C.UTF-8','TZ':'UTC'},timeout=600)


def create_case_directories():
    for state in ('A','B'):
        case=CASE_ROOT/state
        case.mkdir(mode=0o700)
        for name in ('pair','providers','requests'):
            (case/name).mkdir(mode=0o700)


def alias_targets():
    return {CASE_ROOT/s/'providers/selected.vive':s+'.vive' for s in ('A','B')}


def inspect_alias(path, target):
    before = identity(path.lstat())
    require(stat.S_ISLNK(before[-1]) and stat.S_IMODE(before[-1])==0o777
            and os.readlink(path)==target and path.resolve(strict=True)==path.parent/target
            and identity(path.lstat())==before, 'healthy alias target/identity changed')
    return dict(kind='symlink',target=target,canonical=str(path.parent/target),identity=before)


def case_stamp():
    require(CASE_ROOT.resolve(strict=True)==CASE_ROOT and not CASE_ROOT.is_symlink(), 'canonical case root')
    aliases=alias_targets(); result={}
    for path in [CASE_ROOT,*sorted(CASE_ROOT.rglob('*'))]:
        if path in aliases:
            result[str(path)]=inspect_alias(path,aliases[path]); continue
        require(not path.is_symlink(), 'unapproved case symlink')
        info=path.lstat()
        if stat.S_ISDIR(info.st_mode):
            require(stat.S_IMODE(info.st_mode)==0o700,'owned directory mode')
            result[str(path)]=dict(kind='directory',identity=identity(info))
        else:
            stamp,_=inspect_file(path); require(stat.S_IMODE(stamp['identity'][-1])==0o600,'owned file mode')
            result[str(path)]=dict(kind='file',**stamp)
    require(set(map(str,aliases)) <= set(result), 'missing healthy aliases')
    return result


class Controller:
    def __init__(self,args):
        selected()  # No signal, Git, file or helper action while approval is pending.
        initialize_sigchld()
        require(args.root==ROOT and ROOT.resolve(strict=True)==ROOT,'fixed repository')
        self.head=args.source_revision
        require(type(self.head) is str and len(self.head)==40 and set(self.head)<=set('0123456789abcdef')
                and self.head!='0'*40,'external full producing HEAD required')
        self.root=ROOT; self.out=args.artifacts.absolute()
        require(self.out==self.out.resolve() and self.out.parent==ROOT/'.local/object-model-research'
                and not os.path.lexists(self.out),'fresh owned report root')
        self.out.mkdir(mode=0o700); self.protected={}; self.external={}
        self.report=dict(schema='N07-four-healthy-controller/1',status='preparing',source_revision=self.head,
            inputs=[],files=[],actors=[],guards=[],failures=[],first_failure=None,workers_completed=0,
            workers_validated=0,worker_reported_queries=0,source_predicted_snapshot_invocations=8,
            source_predicted_query_child_attempts=8,independent_inner_query_count=None,
            modes={str(m):dict(completed=0,validated=0,reported_queries=0) for m in (0,1)},
            limits='Four static A/B healthy anchors only; no N07 retarget, current Core115, Reference/native or public fact authority.')
        self.save()

    def save(self):
        pending=self.out/'report.tmp'; pending.write_bytes(json.dumps(self.report,indent=2).encode()+b'\n')
        pending.replace(self.out/'report.json')

    def failure(self,stage,error):
        row=dict(stage=stage,type=type(error).__name__,message=str(error))
        if self.report['first_failure'] is None:self.report['first_failure']=deepcopy(row)
        self.report['failures'].append(row); self.report['status']='failed-N07-healthy'; self.save()

    def git(self,*args):
        result=subprocess.run(['/usr/bin/git',*args],cwd=ROOT,capture_output=True,timeout=60)
        require(result.returncode==0 and result.stderr==b'','read-only Git failed'); return result.stdout

    def protect(self,path,expected=None):
        stamp,raw=inspect_file(path,retain=True)
        if expected is not None:exact(stamp,expected)
        self.protected[path]=stamp; return raw

    def source(self,row):
        require(set(row)=={'git','path','bytes','blob'},'closed source selector')
        raw=self.git('show',row['git']+':'+row['path']); exact(dict(bytes=len(raw),blob=blob(raw)),row)
        require(self.protect(ROOT/row['path'],row)==raw,'selected maintained source changed')
        self.report['inputs'].append(deepcopy(row)); return raw

    def own(self,path,raw):
        require(type(raw) is bytes and path==path.resolve()
                and (path.is_relative_to(self.out) or path.is_relative_to(CASE_ROOT))
                and not os.path.lexists(path),'foreign/preexisting owned file')
        path.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_CLOEXEC|os.O_NOFOLLOW,0o600)
        with os.fdopen(fd,'wb') as stream:os.fchmod(stream.fileno(),0o600);stream.write(raw)
        require(self.protect(path)==raw,'owned bytes changed')
        self.report['files'].append(dict(path=str(path),**self.protected[path])); self.save()

    def namespace(self):
        return {name:tree_stamp(ROOT/name) for name in ('surface/compiler','surface/tools','surface/__pycache__')}

    def guard(self,label):
        require(self.git('rev-parse','HEAD').decode().strip()==self.head,'HEAD changed')
        require(self.git('status','--porcelain','--untracked-files=all')==b'','tracked source/index/untracked state changed')
        for path,stamp in {**self.protected,**self.external}.items():
            require(inspect_file(path)[0]==stamp,'protected bytes/identity changed')
        if hasattr(self,'namespace_before'):same(self.namespace(),self.namespace_before,'source namespace/cache changed')
        if hasattr(self,'installation_before'):same(tree_stamp(INSTALLED),self.installation_before,'installation changed')
        if hasattr(self,'interpreter_link'):
            logical,stamp=self.interpreter_link
            require(identity(logical.lstat())==stamp and logical.resolve(strict=True)==Path(self.runtime['interpreter']['canonical']), 'worker Python association changed')
            same(running_python_association(sys.executable,Path(self.runtime['interpreter']['canonical'])),self.controller_python,'caller Python association changed')
        if hasattr(self,'case_before'):same(case_stamp(),self.case_before,'healthy case changed')
        self.report['guards'].append(label); self.save()

    def verify_installation(self,offered,known,recipe):
        same(offered['directory'],str(INSTALLED),'fixed original installation path')
        require(set(offered)=={'directory','directory_identity','files'} and set(offered['files'])==set(known['files'])
                and INSTALLED.resolve(strict=True)==INSTALLED and not INSTALLED.is_symlink()
                and {x.name for x in INSTALLED.iterdir()}==set(known['files']),'exact five-file installation')
        same(identity(INSTALLED.lstat()),offered['directory_identity'],'selected installation directory identity')
        raw={}
        for name,row in known['files'].items():
            require(set(offered['files'][name])=={'bytes','blob','identity'},'closed installed-file fact')
            exact(offered['files'][name],row); raw[name]=self.protect(INSTALLED/name,row)
            same(self.protected[INSTALLED/name],offered['files'][name],'selected installation file identity')
        approval,profile,approval_raw=recipe.approved(ROOT)
        require(raw['approval.json']==approval_raw,'original external29 approval bytes')
        actual_profile=json.loads(raw['profile.json']); recipe.verify_offered_profile(ROOT,actual_profile)
        same(actual_profile,profile,'complete original43 profile')
        require(blob(json.dumps(profile,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode())==INSTALLATION,'canonical profile identity')
        bundle=json.loads(raw['bundle.json']); require(set(bundle)=={'schema','members'} and bundle['schema']=='vive-captured-bundle/1'
            and len(bundle['members'])==len(approval['members'])==43,'bundle43')
        for row,expected in zip(bundle['members'],approval['members']):
            require(set(row)=={'module','source_b64'} and row['module']==expected['module'],'complete bundle member/order')
            decoded=base64.b64decode(row['source_b64'],validate=True); exact(dict(bytes=len(decoded),blob=blob(decoded)),expected)
        manifest=dict(profile_name=approval['profile_name'],installation=INSTALLATION,approval_git=APPROVAL['git'],
            approval_path=APPROVAL['path'],approval_blob=blob(approval_raw),compiler_revision=approval['compiler_revision'],
            bootstrap_blob=approval['bootstrap']['blob'],member_count=43,source_bytes=493257,members=approval['members'])
        same(json.loads(raw['manifest.json']),manifest,'complete installation manifest')
        exact(dict(bytes=len(raw['captured_loader.py']),blob=blob(raw['captured_loader.py'])),approval['bootstrap'])
        self.installation_before=tree_stamp(INSTALLED)

    def preflight(self):
        require(Path(__file__).resolve()==ROOT/HERE/'check.py','promote reviewed controller first')
        self.guard('initial')
        require(self.git('rev-parse',PARENT_REVISION+':surface/compiler').decode().strip()==PARENT_COMPILER_TREE
                and self.git('rev-parse',self.head+':surface/compiler').decode().strip()==PARENT_COMPILER_TREE,'reviewed parent compiler differs')
        require(self.protect(ROOT/HERE/'check.py')==self.git('show',self.head+':'+HERE+'check.py'),'controller object changed')
        authority=json.loads(self.source(selected()))
        require(set(authority)=={'schema','artifacts','case_root','manual','reader','process_approval','interpreter','query','installation','namespace_blob'}
                and authority['schema']=='Root-N07-healthy-execution/1','closed Root execution selection')
        same([authority['artifacts'],authority['case_root']],[str(self.out),str(CASE_ROOT)],'selected fresh outputs')
        same(authority['manual'],MANUAL,'fixed manual selection');same(authority['reader'],READER,'fixed reader selection')
        self.runtime=json.loads(self.source(RUNTIME)); approval_raw=self.source(APPROVAL)
        manifest=json.loads(self.source(MANUAL)); data={}
        for row in manifest['files']:
            data[row['name']]=self.source(dict(git=MANUAL['git'],path=HERE+row['name'],bytes=row['bytes'],blob=row['blob']))
        self.inputs=json.loads(data['INPUTS.json'])
        reader_raw=self.source(READER); recipe_raw=self.source(RECIPE)
        same(authority['process_approval'],OS_APPROVAL,'fixed OS approval selection')
        approval=json.loads(self.source(OS_APPROVAL));same(approval['helper'],PROCESS,'fixed Linux helper')
        require(approval['schema']=='Root-Linux-process-OS-approval/1' and approval['actual_OS_smoke']['completed_actors']==6
                and approval['actual_OS_smoke']['actual_exit']==0,'qualified six-case helper required')
        process_raw=self.source(PROCESS)
        recipe=load(ROOT/RECIPE['path'],recipe_raw,'_N07_healthy_recipe')
        self.verify_installation(authority['installation'],self.inputs['healthy_installation'],recipe)
        interpreter=authority['interpreter']; known=self.runtime['interpreter']
        require(set(interpreter)=={'invocation','canonical','bytes','blob','identity','logical_identity'},'closed interpreter fact')
        for key in known:same(interpreter[key],known[key],'selected Python image')
        target=Path(known['canonical']);stamp,_=inspect_file(target);exact(stamp,known)
        same(stamp['identity'],interpreter['identity'],'fresh interpreter identity');self.external[target]=stamp
        logical=Path(known['invocation']);same(identity(logical.lstat()),interpreter['logical_identity'],'fresh Python logical identity')
        require(logical.resolve(strict=True)==target and os.access(logical,os.X_OK),'executable interpreter alias')
        self.interpreter_link=(logical,identity(logical.lstat()));self.controller_python=running_python_association(sys.executable,target)
        self.report['controller_python']=deepcopy(self.controller_python)
        require(set(authority['query'])=={'artifact','build_record'},'complete query owner selection')
        for kind in ('artifact','build_record'):
            expected=self.runtime['query'][kind]; row=authority['query'][kind];path=ROOT/expected['path']
            require(set(row)=={'path','bytes','blob','identity'},'closed query fact');same(row['path'],str(path),'fixed historical query path')
            stamp,_=inspect_file(path);exact(stamp,expected);exact(stamp,row);same(stamp['identity'],row['identity'],'fresh query/owner identity');self.external[path]=stamp
        self.namespace_before=self.namespace();same(blob(request_bytes(self.namespace_before)[:-1]),authority['namespace_blob'],'Root-selected live namespace')
        self.reader=load(ROOT/READER['path'],reader_raw,'_N07_healthy_reader').Reader(ROOT/HERE)
        self.process=load(ROOT/PROCESS['path'],process_raw,'_N07_healthy_process')
        self.registered=tuple(request_bytes(fixed_actor(i)) for i in range(4))
        for i,row in enumerate(self.inputs['actors']):
            actor=fixed_actor(i)
            for key in ('id','state','mode','argv','cwd','environment','request_path'):same(actor[key],row[key],'independent literal manual actor')
            same(actor['request'],row['request_json'],'independent literal six-key request')
            same(actor['request'],self.reader.expected_request(actor['id']),'reader request association')
        require(len(self.inputs['actors'])==4,'exact four manual actors')
        self.guard('before-staging')
        require(CASE_ROOT==CASE_ROOT.resolve() and not os.path.lexists(CASE_ROOT),'fresh fixed case root')
        CASE_ROOT.mkdir(mode=0o700);create_case_directories()
        source=self.git('show',SOURCE['git']+':'+SOURCE['path']);exact(dict(bytes=len(source),blob=blob(source)),SOURCE)
        provider=self.git('show',PROVIDER['git']+':'+PROVIDER['path']);exact(dict(bytes=len(provider),blob=blob(provider)),PROVIDER)
        for state in ('A','B'):
            case=CASE_ROOT/state
            for relative,raw in [('pair/source.vive',source),('providers/reader.vive',b'import selected.vive\n'),('providers/A.vive',provider),('providers/B.vive',provider)]:self.own(case/relative,raw)
            os.symlink(state+'.vive',case/'providers/selected.vive')
        for i in range(4):
            actor=fixed_actor(i);self.own(Path(actor['request_path']),request_bytes(actor['request']))
        self.case_before=case_stamp();self.report.update(case_inputs=self.case_before,planned=[json.loads(x) for x in self.registered],status='ready')
        self.guard('before-first-worker')

    def invoke(self,index,actor):
        same(actor,fixed_actor(index),'independent exact argv/request order')
        require(len(self.report['actors'])==index,'four immutable actor order')
        same(actor['request'],self.reader.expected_request(actor['id']),'sent request association')
        self.guard('before:'+str(index)); row=deepcopy(actor);row.update(outcome='attempted',validated=False)
        self.report['actors'].append(row);self.save();directory=self.out/'workers'/str(index).zfill(2)
        try:
            result=self.process.run_process(actor['argv'],cwd=actor['cwd'],env=actor['environment'],timeout=actor['timeout'],binary=True)
        except BaseException as error:
            row['outcome']=type(error).__name__;self.failure('process:'+str(index),error)
            for channel in ('stdout','stderr'):
                try:self.own(directory/(channel+'.bin'),getattr(error,channel,b'') or b'')
                except BaseException as secondary:self.failure('retain-error:'+channel,secondary)
            raise
        for channel in ('stdout','stderr'):self.own(directory/(channel+'.bin'),getattr(result,channel))
        row.update(outcome='completed',returncode=result.returncode);self.report['workers_completed']+=1
        mode=self.report['modes'][str(actor['mode'])];mode['completed']+=1;self.save();self.guard('after:'+str(index))
        facts=self.reader.receive(actor['id'],sent_request=actor['request'],returncode=result.returncode,stdout=result.stdout,stderr=result.stderr)
        count=json.loads(result.stdout)['result']['dependencies']['query']['checked_queries']
        require(type(count) is int and count==2,'validated worker-reported query count')
        row.update(validated=True,facts_blob=blob(request_bytes(facts)[:-1]));self.report['workers_validated']+=1
        self.report['worker_reported_queries']+=count;mode['validated']+=1;mode['reported_queries']+=count;self.save()

    def run(self):
        for i,registered in enumerate(self.registered):self.invoke(i,json.loads(registered))
        same([self.report[k] for k in ('workers_completed','workers_validated','worker_reported_queries')],[4,4,8],'four-worker complete cohort')
        for mode in self.report['modes'].values():same(mode,dict(completed=2,validated=2,reported_queries=4),'complete mode counts')
        self.guard('final');self.report['status']='passed-four-N07-healthy-workers';self.save()


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--root',type=Path,required=True)
    parser.add_argument('--source-revision',required=True);parser.add_argument('--artifacts',type=Path,required=True)
    controller=Controller(parser.parse_args())
    try:controller.preflight();controller.run()
    except BaseException as error:controller.failure('controller',error)
    finally:
        try:controller.guard('finally')
        except BaseException as error:controller.failure('final-guard',error)
    require(controller.report['status']=='passed-four-N07-healthy-workers' and not controller.report['failures'],'qualification failed; preserve first streams')


if __name__=='__main__':main()
