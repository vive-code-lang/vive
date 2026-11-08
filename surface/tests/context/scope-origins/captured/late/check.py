# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Sixteen fixed late-origin actors under separately selected Root authority."""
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
PUBLIC = 'surface/tests/context/scope-origins/captured/'
HERE = PUBLIC + 'late/'
ROOT_SELECTION = dict(git='19f27f049689e1459086709d4dcdb59002ba8770',
    path=HERE+'execution-selection.json',bytes=12148,blob='f1cdc8099ae81ae4fec81b4ce41682c6c376efaa')
ENCODING_SELECTION = dict(git='a7e6ffbc04989381679a97922c1a4c978e97e2c4',path=HERE+'encoding-selection.json',bytes=3862,blob='a6e015c3a5f34eba5d35c6f2e0489f0ec7e2a28a')
ENCODING_RECEIPT = dict(path='/tmp/vive-origin-late-encodings-20261108-01/receipt.json',bytes=71773,blob='5c00592d2143d453df970192add2fdb0714039ad')
RECEIVER_GIT = '210abbe0369c85bc5d4db0446754f797e4a934df'
PARENT_REVISION = '57a06d2ccf5917d0ee215983d14866453bd901f3'
PARENT_COMPILER_TREE = '95dfcdef654854ec5b7406f95e0b26ee51913896'
PACKET = '48600144e9b8a93262714b1bdd272506c50aeb72'
CONTROLS = ('N06-source-bytes','N07-import-retarget','N09-late-module-loader','N10-late-single-owner')
PREFIXES = ('n06-source-bytes','n07-import-retarget','n09-late-module-loader','n10-late-single-owner')
HEALTHY_DIRECTORY = ROOT/'.local/object-model-research/scoped-origin-positive-01/installation'
IDENTITIES = ('622f67a3d9ad2bbf0f78f991c9ff9ee428f93f75',
              '308f4f5145478e357ceee5e8f067eab9311b59d4','5cdcd465493bb3c504370b052daf779ac30b74c6',
              '599eb001b59f48a64ad5dcbf77ad93154bdee4e1','929ca80c0ca4afb1563d9180777629adcc9e1c66')
RUNTIME = dict(git='91018afd83d47c70610454e6e961c6d5bd267aed',path=PUBLIC+'runtime-selection.json',bytes=4857,blob='e075bb250e9d4d690d1dba2461a3d4c7704c2039')
PROCESS = dict(git='fb8bf7aebac174bc1d93c6fa748238e9a820ce58',path='surface/tests/cross_layer/linux_processes.py',bytes=4686,blob='ac4b2db41d7bb290bc9c78144357560458f64e59')
OS_APPROVAL = dict(git='9f0965290b976fcf078c164bea7a1db35812a1ff',path='surface/tests/cross_layer/process-smoke/approval.json',bytes=2076,blob='f3b1d26cf8ffc257fed68ca4a40b4d8d8edf37c7')
RECIPES = {
 'healthy':dict(git='cac427124d108c63186d4c3981f0f89092243b56',path=PUBLIC+'installation.py',bytes=7224,blob='0ff601574828a3aaf14887a51ef868c205c5826f'),
 'late':dict(git='6820f6da157d391c3da61af20225a47201ce7dde',path=HERE+'installation.py',bytes=11014,blob='7b11298a432227a83a6a804bc00845c4c7dede69')}
RECEIVER = dict(git=RECEIVER_GIT,path=HERE+'receiver.py',bytes=7472,blob='f422ac7dbf6c9a94d6e526332d0c8dd1eb7dae08')
MANUAL = {
 'ACTORS.json':(PACKET,36604,'d8d7340eb0746f4eb71419de23d3218461431c7e'),
 'INPUTS.json':(PACKET,23495,'7cec0d5ea6681ec0f5d2f40e14fff7785cfdfd80'),
 'COUNTS.json':(PACKET,2927,'c280c535ead976dbc96355bef0d57d4ad7291747'),
 'HEALTHY-W.json':(PACKET,144856,'e8e5cb70ca75da611630ff0aa549924e32e67b0c'),
 'FAULT-W.json':(PACKET,31548,'fa942f724251574f15e9dfc1ef7c7cda78928800'),
 'identities.json':('adf083d78d52d6df2dd0bbe934bcbe1a87992933',4787,'d2044cf836ca4e916c559d4577c623460d38fc6b'),
 'BOUND-FAULT-W.json':('eb07e1acc14156bd2f3ab28f0af7ae3f98938c0d',31771,'9bc44b71aeb6b1ef96a42b8a1603088183ba8f71'),
 'POSTSTATES.md':('eb07e1acc14156bd2f3ab28f0af7ae3f98938c0d',2817,'834358d7d31933655bcdda279d5848f4f8ec9835')}


def require(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode('ascii')+b'\0'+raw).hexdigest()


def request_bytes(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode('utf-8')+b'\n'


def same(actual, expected, reason):
    require(type(actual) is type(expected) and request_bytes(actual)==request_bytes(expected),reason)


def selected():
    require(ROOT_SELECTION is not None,'Root execution selection pending')
    require(ENCODING_SELECTION is not None,'Root encoding selection pending')
    require(RECEIVER_GIT is not None,'Root receiver publication pending')
    for row in (ROOT_SELECTION,ENCODING_SELECTION):
        require(type(row) is dict and set(row)=={'git','path','bytes','blob'},'closed Root selector')
    return deepcopy(ROOT_SELECTION)


def initialize_sigchld():
    require(sys.platform=='linux' and sys.implementation.name=='cpython'
            and tuple(sys.version_info[:3])==(3,12,7),'reviewed Linux CPython3.12.7 required')
    signal.signal(signal.SIGCHLD,signal.SIG_DFL)


def identity(value):
    return [value.st_dev,value.st_ino,value.st_size,value.st_mtime_ns,value.st_ctime_ns,value.st_mode]


def inspect_file(path, *, retain=False):
    require(path.is_absolute() and path==path.resolve(strict=True) and not path.is_symlink(),'redirected input')
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_CLOEXEC|os.O_NONBLOCK|os.O_NOFOLLOW),'rb') as stream:
        before=os.fstat(stream.fileno());require(stat.S_ISREG(before.st_mode),'nonregular input')
        digest=hashlib.sha1(b'blob '+str(before.st_size).encode('ascii')+b'\0');chunks=[];total=0
        while chunk:=stream.read(1024*1024):
            digest.update(chunk);total+=len(chunk)
            if retain:chunks.append(chunk)
        require(identity(os.fstat(stream.fileno()))==identity(before)==identity(path.lstat())
                and path==path.resolve(strict=True) and total==before.st_size,'input changed during read')
    return dict(bytes=total,blob=digest.hexdigest(),identity=identity(before)),b''.join(chunks) if retain else None


def exact(actual, expected):
    require(type(expected['bytes']) is int and actual['bytes']==expected['bytes'] and actual['blob']==expected['blob'],'selected bytes differ')


def tree_stamp(directory):
    if not directory.exists():
        require(not directory.is_symlink(),'dangling namespace link');return None
    result={}
    for path in [directory,*sorted(directory.rglob('*'))]:
        require(not path.is_symlink(),'namespace/installation link')
        info=path.lstat()
        result[str(path)]=dict(kind='directory',identity=identity(info)) if stat.S_ISDIR(info.st_mode) else dict(kind='file',**inspect_file(path)[0])
    return result


def load(path, raw, name):
    require(name not in sys.modules,'reused observer module')
    module=types.ModuleType(name);module.__file__=str(path);sys.modules[name]=module
    exec(compile(raw,str(path),'exec',dont_inherit=True),module.__dict__)
    return module


def running_python_association(logical, target):
    logical=Path(logical)
    require(logical.is_absolute() and logical.resolve(strict=True)==target,'running controller Python image differs')
    return dict(logical=str(logical),canonical=str(target),logical_identity=identity(logical.lstat()))


def case_roots():
    return tuple(Path('/tmp/vive-origin-'+prefix+'-20261107-m'+str(mode)) for prefix in PREFIXES for mode in (0,1))


def fixed_actor(index, installations):
    require(type(index) is int and 0<=index<16,'sixteen-worker bound')
    control=CONTROLS[index//4];mode=index%4//2;kind='healthy' if index%2==0 else 'fault'
    root=case_roots()[index//2];pair=control+'/m'+str(mode);request_path=root/'requests'/(kind+'.json')
    directory=HEALTHY_DIRECTORY if kind=='healthy' else Path(installations[control]['directory'])
    request=dict(schema='internal-captured-bridge-request/1',source=str(root/'pair/source.vive'),
        provider=str(root/'providers/reader.vive'),artifact=str(ROOT/'docs/research/results/surface-custody-context/sealed-query/normal/inputs/declarations.elf'),
        build_record=str(ROOT/'docs/research/results/surface-custody-context/integration/core-integration-private-groups/query-build-record.json'),
        selection=dict(function=3,function_span=[11,1,11,7],statement=2,head_span=[13,34,13,40]))
    return dict(index=index,id=pair+'/'+kind,pair=pair,control=control,kind=kind,mode=mode,root=str(root),
        request=request,request_path=str(request_path),argv=['/usr/sbin/python3','-I','-S','-B',*(['-O']if mode else[]),
        str(directory/'captured_loader.py'),str(directory/'profile.json'),str(directory/'bundle.json'),str(request_path)],
        cwd=str(ROOT),environment={'PATH':'/usr/sbin:/usr/bin:/bin','LC_ALL':'C.UTF-8','TZ':'UTC'},timeout=600)


def case_stamp():
    aliases={root/'providers/selected.vive' for root in case_roots()[2:4]};result={}
    for root in case_roots():
        require(root==root.resolve(strict=True) and not root.is_symlink(),'canonical owned root')
        for path in [root,*sorted(root.rglob('*'))]:
            info=path.lstat();stamp=identity(info)
            if path in aliases:
                target=os.readlink(path)
                require(stat.S_ISLNK(info.st_mode) and stat.S_IMODE(info.st_mode)==0o777 and target in ('A.vive','B.vive')
                        and path.resolve(strict=True)==path.parent/target and identity(path.lstat())==stamp,'selected alias kind/target')
                result[str(path)]=dict(kind='symlink',target=target,canonical=str(path.parent/target),identity=stamp)
            elif stat.S_ISDIR(info.st_mode):
                require(stat.S_IMODE(info.st_mode)==0o700 and not path.is_symlink(),'owned directory mode/kind')
                result[str(path)]=dict(kind='directory',identity=stamp,names=sorted(p.name for p in path.iterdir()))
            else:
                require(not path.is_symlink(),'unknown case link');row=inspect_file(path)[0]
                require(stat.S_IMODE(row['identity'][-1])==0o600,'owned regular mode')
                result[str(path)]=dict(kind='file',**row)
    return result


def poststate(before, after, actor):
    """Only frozen N06/N07 changes are allowed; every other node is exact."""
    require(set(before)==set(after),'case node set changed');allowed=set();root=Path(actor['root'])
    if actor['kind']=='fault' and actor['control']=='N06-source-bytes':
        key=str(root/'pair/source.vive');a,b=before[key],after[key];allowed.add(key)
        same([a['kind'],a['bytes'],a['blob']],['file',773,'37b0feab81b919c1cc545c903c25c3dfe1d0cb08'],'N06 original source')
        same([b['kind'],b['bytes'],b['blob']],['file',774,'f3bbde5857f5965ebbf0486fd9f1f171d861b716'],'N06 exact appended LF')
        same([a['identity'][i]for i in(0,1,5)],[b['identity'][i]for i in(0,1,5)],'N06 device/inode/mode')
    if actor['kind']=='fault' and actor['control']=='N07-import-retarget':
        alias=str(root/'providers/selected.vive');directory=str(root/'providers');allowed.update((alias,directory))
        a,b=before[alias],after[alias]
        same([a['kind'],a['target'],a['canonical']],['symlink','A.vive',str(root/'providers/A.vive')],'N07 original alias')
        same([b['kind'],b['target'],b['canonical']],['symlink','B.vive',str(root/'providers/B.vive')],'N07 final alias')
        require(a['identity'][0]==b['identity'][0] and a['identity'][1]!=b['identity'][1]
                and a['identity'][2]==b['identity'][2]==6 and a['identity'][5]==b['identity'][5]
                and stat.S_IMODE(b['identity'][5])==0o777,'N07 distinct same-device symlink')
        a,b=before[directory],after[directory]
        same([a['kind'],a['names']],['directory',['A.vive','B.vive','reader.vive','selected.vive']],'N07 original provider names')
        same([b['kind'],b['names']],[a['kind'],a['names']],'N07 final provider names')
        same([a['identity'][i]for i in(0,1,5)],[b['identity'][i]for i in(0,1,5)],'N07 provider directory device/inode/mode')
    for key in before:
        if key not in allowed:same(after[key],before[key],'unselected case bytes/identity changed: '+key)


class Controller:
    def __init__(self,args):
        selected()  # Refuse before signals, Git, helpers or filesystem action.
        initialize_sigchld()
        require(args.root==ROOT and ROOT.resolve(strict=True)==ROOT,'fixed repository')
        self.head=args.source_revision
        require(type(self.head)is str and len(self.head)==40 and set(self.head)<=set('0123456789abcdef'),'full producing HEAD')
        self.out=args.artifacts.absolute()
        require(self.out==self.out.resolve() and self.out.parent==ROOT/'.local/object-model-research'
                and not os.path.lexists(self.out),'fresh owned report root')
        self.out.mkdir(mode=0o700);(self.out/'workers').mkdir(mode=0o700)
        self.protected={};self.external={};self.installation_before={};self.created_case_files={};self.created_aliases={}
        self.report=dict(schema='late-origin-sixteen-controller/1',status='preparing',source_revision=self.head,
            inputs=[],files=[],actors=[],guards=[],failures=[],first_failure=None,workers_completed=0,workers_validated=0,
            healthy=0,fault=0,healthy_reported_queries=0,predicted_snapshot_invocations=32,
            predicted_child_attempts=32,independent_inner_process_count=None,
            modes={str(m):dict(completed=0,validated=0,healthy=0,fault=0,healthy_reported_queries=0)for m in(0,1)},
            limits='Sixteen selected observations only; predicted child attempts are not independently observed processes. No mutation telemetry, native/Core admission, public fact or whole-agent cost claim.')
        self.save()

    def save(self):
        pending=self.out/'report.tmp';pending.write_bytes(json.dumps(self.report,indent=2).encode()+b'\n');pending.replace(self.out/'report.json')

    def failure(self,stage,error):
        row=dict(stage=stage,type=type(error).__name__,message=str(error))
        if self.report['first_failure']is None:self.report['first_failure']=deepcopy(row)
        self.report['failures'].append(row);self.report['status']='failed-late-origin';self.save()

    def git(self,*args):
        result=subprocess.run(['/usr/bin/git',*args],cwd=ROOT,capture_output=True,timeout=60)
        require(result.returncode==0 and result.stderr==b'','read-only Git failed');return result.stdout

    def protect(self,path,expected=None):
        stamp,raw=inspect_file(path,retain=True)
        if expected is not None:exact(stamp,expected)
        self.protected[path]=stamp;return raw

    def source(self,row):
        require(type(row)is dict and set(row)=={'git','path','bytes','blob'} and type(row['git'])is str,'closed source selector')
        raw=self.git('show',row['git']+':'+row['path']);exact(dict(bytes=len(raw),blob=blob(raw)),row)
        require(self.protect(ROOT/row['path'],row)==raw,'maintained source differs from addressed object')
        self.report['inputs'].append(deepcopy(row));self.save();return raw

    def own(self,path,raw):
        require(type(raw)is bytes and path==path.resolve() and path.parent.is_dir()
                and (path.is_relative_to(self.out) or any(path.is_relative_to(r)for r in case_roots()))
                and not os.path.lexists(path),'foreign/preexisting owned file')
        with os.fdopen(os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_CLOEXEC|os.O_NOFOLLOW,0o600),'wb')as f:
            os.fchmod(f.fileno(),0o600);f.write(raw)
        stamp,actual=inspect_file(path,retain=True);require(actual==raw,'owned write differs')
        # Case inputs have complete, stage-specific guards in case_current;
        # N06's one selected file must not receive a contradictory immutable stamp.
        if path.is_relative_to(self.out):self.protected[path]=stamp
        else:self.created_case_files[path]=stamp
        self.report['files'].append(dict(path=str(path),**stamp));self.save()

    def namespace(self):
        return {name:tree_stamp(ROOT/name)for name in('surface/compiler','surface/tools','surface/__pycache__')}

    def guard(self,label,transition=None):
        require(self.git('rev-parse','HEAD').decode().strip()==self.head,'HEAD changed')
        require(self.git('status','--porcelain','--untracked-files=all')==b'','tracked source/index/untracked state changed')
        for path,stamp in {**self.protected,**self.external}.items():
            require(inspect_file(path)[0]==stamp,'protected bytes/identity changed: '+str(path))
        if hasattr(self,'namespace_before'):same(self.namespace(),self.namespace_before,'namespace/cache changed')
        for directory,before in self.installation_before.items():same(tree_stamp(directory),before,'installation changed')
        if hasattr(self,'interpreter_link'):
            path,stamp=self.interpreter_link;target=Path(self.runtime['interpreter']['canonical'])
            require(identity(path.lstat())==stamp and path.resolve(strict=True)==target,'worker Python association changed')
            same(running_python_association(sys.executable,target),self.controller_python,'caller Python association changed')
        if hasattr(self,'case_current'):
            current=case_stamp();self.report['last_observed_case_state']=deepcopy(current);self.save()
            if transition is None:same(current,self.case_current,'case state changed outside selected worker')
            else:
                poststate(self.case_current,current,transition)
                self.case_current=current
            self.report['final_case_state']=deepcopy(current)
        self.report['guards'].append(label);self.save()

    def verify_installation(self,key,offered,recipe,known_files,selected_approval):
        directory=HEALTHY_DIRECTORY if key=='healthy' else Path('/tmp/vive-origin-late-encodings-20261108-01')/key/'installation'
        require(type(offered)is dict and set(offered)=={'directory','directory_identity','files'}
                and offered['directory']==str(directory) and directory==directory.resolve(strict=True)
                and not directory.is_symlink(),'fixed installation directory')
        same(identity(directory.lstat()),offered['directory_identity'],'selected installation directory identity')
        names={'approval.json','profile.json','bundle.json','manifest.json','captured_loader.py'}
        require(set(offered['files'])==set(known_files)==names and {p.name for p in directory.iterdir()}==names,'complete five-file installation')
        raw={}
        for name,known in known_files.items():
            row=offered['files'][name];require(set(row)=={'bytes','blob','identity'},'closed installed file fact')
            exact(row,known);raw[name]=self.protect(directory/name,known)
            same(self.protected[directory/name],row,'fresh installation file identity')
            if 'identity'in known:same(row,known,'original encoded file identity')
        if key=='healthy':
            approval,profile,approval_raw=recipe.approved(ROOT);recipe.verify_offered_profile(ROOT,self.strict(raw['profile.json']))
        else:
            approval,profile,approval_raw=recipe.approved(ROOT,key);recipe.verify_offered_profile(ROOT,key,self.strict(raw['profile.json']))
        require(raw['approval.json']==approval_raw,'complete external approval bytes')
        same(self.strict(raw['profile.json']),profile,'complete profile')
        identity_expected=IDENTITIES[0]if key=='healthy'else IDENTITIES[1+CONTROLS.index(key)]
        require(blob(json.dumps(profile,sort_keys=True,separators=(',',':'),ensure_ascii=True,allow_nan=False).encode('ascii'))==identity_expected,'fixed canonical profile identity')
        bundle=self.strict(raw['bundle.json'])
        require(set(bundle)=={'schema','members'} and bundle['schema']=='vive-captured-bundle/1'
                and type(bundle['members'])is list and len(bundle['members'])==len(approval['members'])==43,'complete bundle43')
        for actual,expected in zip(bundle['members'],approval['members']):
            require(set(actual)=={'module','source_b64'} and actual['module']==expected['module'] and type(actual['source_b64'])is str,'bundle member/order')
            decoded=base64.b64decode(actual['source_b64'],validate=True);exact(dict(bytes=len(decoded),blob=blob(decoded)),expected)
        metadata=dict(profile_name=approval['profile_name'],installation=identity_expected,approval_git=selected_approval['git'],
            approval_path=selected_approval['path'],approval_blob=blob(approval_raw),compiler_revision=approval['compiler_revision'],
            bootstrap_blob=approval['bootstrap']['blob'],member_count=43,source_bytes=approval['source_bytes'],members=approval['members'])
        if key!='healthy':metadata['variant']=key
        same(self.strict(raw['manifest.json']),metadata,'complete installation manifest')
        exact(dict(bytes=len(raw['captured_loader.py']),blob=blob(raw['captured_loader.py'])),approval['bootstrap'])
        self.installation_before[directory]=tree_stamp(directory)

    def preflight(self):
        require(Path(__file__).resolve()==ROOT/HERE/'check.py','promote reviewed controller first')
        self.guard('initial')
        require(self.git('rev-parse',PARENT_REVISION+':surface/compiler').decode().strip()==PARENT_COMPILER_TREE
                and self.git('rev-parse',self.head+':surface/compiler').decode().strip()==PARENT_COMPILER_TREE,'reviewed parent compiler differs')
        require(self.protect(ROOT/HERE/'check.py')==self.git('show',self.head+':'+HERE+'check.py'),'controller source changed')
        authority=json.loads(self.source(selected()))
        require(set(authority)=={'schema','artifacts','case_roots','receiver','encoding_selection','encoding_receipt',
                'process_approval','interpreter','query','installations','namespace_blob'}
                and authority['schema']=='Root-late-origin-execution/1','closed Root execution record')
        same([authority['artifacts'],authority['case_roots']],
             [str(self.out),list(map(str,case_roots()))],'fixed output/case selections')
        same(authority['receiver'],RECEIVER,'fixed receiver source')
        same(authority['encoding_selection'],ENCODING_SELECTION,'fixed data-encoding selection')
        same(authority['process_approval'],OS_APPROVAL,'fixed process OS approval')
        data={name:self.source(dict(git=revision,path=HERE+name,bytes=size,blob=digest))for name,(revision,size,digest)in MANUAL.items()}
        self.inputs=json.loads(data['INPUTS.json']);self.manual_actors=json.loads(data['ACTORS.json'])['actors']
        self.runtime=json.loads(self.source(RUNTIME))
        interpreter=authority['interpreter'];known=self.runtime['interpreter']
        require(set(interpreter)=={'invocation','canonical','bytes','blob','identity','logical_identity'},'closed interpreter fact')
        for key,value in known.items():same(interpreter[key],value,'fixed interpreter image')
        target=Path(known['canonical']);stamp,_=inspect_file(target);exact(stamp,known)
        same(stamp['identity'],interpreter['identity'],'fresh interpreter identity');self.external[target]=stamp
        logical=Path(known['invocation']);same(identity(logical.lstat()),interpreter['logical_identity'],'fresh logical link identity')
        require(logical.resolve(strict=True)==target and os.access(logical,os.X_OK),'worker interpreter alias')
        self.interpreter_link=(logical,identity(logical.lstat()));self.controller_python=running_python_association(sys.executable,target)
        self.report['controller_python']=deepcopy(self.controller_python)
        encoding=json.loads(self.source(ENCODING_SELECTION))
        require(encoding['schema']=='Root-late-origin-encoding-selection/1' and encoding['worker_execution']is False
                and encoding['query_execution']is False and encoding['runtime_approval']is False,'encoding is not execution approval')
        same(encoding['recipe'],RECIPES['late'],'fixed encoding recipe')
        receipt_fact=authority['encoding_receipt'];require(set(receipt_fact)=={'path','bytes','blob','identity'},'closed encoding receipt fact')
        same({k:receipt_fact[k]for k in('path','bytes','blob')},ENCODING_RECEIPT,'fixed encoding receipt object')
        receipt_path=Path(receipt_fact['path']);receipt=json.loads(self.protect(receipt_path,receipt_fact))
        same(self.protected[receipt_path]['identity'],receipt_fact['identity'],'selected encoding receipt identity')
        require(receipt['producer']=='e9d31bd71bee169a1f284737c9cbeb4ee886bce0'
                and receipt['selection_revision']==ENCODING_SELECTION['git'] and receipt['first_failure']is None
                and receipt['workers']==receipt['queries']==receipt['captured_members_executed']==0,'fixed data-only encoding receipt')
        same([r['variant']for r in receipt['installations']],list(CONTROLS),'four encoded installations')
        encoded={r['variant']:r for r in receipt['installations']}
        require(type(authority['installations'])is dict and set(authority['installations'])=={'healthy',*CONTROLS},'five selected installations')
        self.installations=authority['installations']
        reader_raw=self.source(RECEIVER);module=load(ROOT/RECEIVER['path'],reader_raw,'_late_receiver')
        self.strict=module.strict_json;self.reader=module.Receiver(ROOT)
        healthy_recipe=load(ROOT/RECIPES['healthy']['path'],self.source(RECIPES['healthy']),'_late_healthy_recipe')
        late_recipe=load(ROOT/RECIPES['late']['path'],self.source(RECIPES['late']),'_late_recipe')
        self.verify_installation('healthy',self.installations['healthy'],healthy_recipe,self.inputs['healthy_installation']['files'],self.inputs['healthy_installation']['approval'])
        identity_rows=json.loads(data['identities.json'])['rows']
        for control,identity_row in zip(CONTROLS,identity_rows):
            same(identity_row['id'],control,'fixed profile control')
            self.source({k:identity_row['source_approval'][k]for k in('git','path','bytes','blob')})
            known={r['name']:{k:r[k]for k in('bytes','blob','identity')}for r in encoded[control]['files']}
            self.verify_installation(control,self.installations[control],late_recipe,known,identity_row['source_approval'])
        require(set(authority['query'])=={'artifact','build_record'},'complete query/owner selection')
        for kind in('artifact','build_record'):
            known=self.runtime['query'][kind];row=authority['query'][kind];path=ROOT/known['path']
            require(set(row)=={'path','bytes','blob','identity'},'closed historical tool fact')
            same(row['path'],str(path),'fixed historical query/owner path');stamp,_=inspect_file(path);exact(stamp,known);exact(stamp,row)
            same(stamp['identity'],row['identity'],'fresh historical tool identity');self.external[path]=stamp
        os_approval=json.loads(self.source(OS_APPROVAL));same(os_approval['helper'],PROCESS,'fixed qualified helper')
        require(os_approval['schema']=='Root-Linux-process-OS-approval/1'
                and os_approval['actual_OS_smoke']['completed_actors']==6 and os_approval['actual_OS_smoke']['actual_exit']==0,'actual six-case Linux approval')
        process_raw=self.source(PROCESS)
        self.namespace_before=self.namespace();same(blob(request_bytes(self.namespace_before)[:-1]),authority['namespace_blob'],'Root-selected live namespace')
        self.registered=tuple(request_bytes(fixed_actor(i,self.installations))for i in range(16))
        require(len(self.manual_actors)==16,'sixteen fixed manual actors')
        for index,manual in enumerate(self.manual_actors):
            actor=fixed_actor(index,self.installations)
            for key in('index','id','pair','control','kind','mode','root','request','request_path','cwd','environment'):
                same(actor[key],manual[key],'independent exact actor '+key)
            expected_argv=deepcopy(manual['argv'])
            if actor['kind']=='fault':
                slots=[4+actor['mode'],5+actor['mode'],6+actor['mode']]
                same(manual['unbound_argv_indices'],slots,'only three historical installation slots')
                for slot,name in zip(slots,('captured_loader.py','profile.json','bundle.json')):
                    require(expected_argv[slot]is None,'historical fault argv slot')
                    expected_argv[slot]=str(Path(self.installations[actor['control']]['directory'])/name)
            same(actor['argv'],expected_argv,'independent full argv')
            same(actor['request'],self.reader.expected_request(actor['id']),'receiver request association')
            exact(dict(bytes=len(request_bytes(actor['request'])),blob=blob(request_bytes(actor['request']))),dict(bytes=manual['request_bytes'],blob=manual['request_blob']))
        self.guard('before-staging')
        for root in case_roots():require(root==root.resolve() and not os.path.lexists(root),'fresh fixed owned root')
        for root in case_roots():
            root.mkdir(mode=0o700)
            for name in('pair','providers','requests'):(root/name).mkdir(mode=0o700)
            self.own(root/'pair/source.vive',self.inputs['source_pre_utf8'].encode('utf-8'))
            if root in case_roots()[2:4]:
                self.own(root/'providers/reader.vive',self.inputs['wrapper_utf8'].encode('utf-8'))
                for name in('A.vive','B.vive'):self.own(root/'providers'/name,self.inputs['provider_utf8'].encode('utf-8'))
                alias=root/'providers/selected.vive';os.symlink('A.vive',alias)
                self.created_aliases[str(alias)]=dict(kind='symlink',target='A.vive',canonical=str(root/'providers/A.vive'),identity=identity(alias.lstat()))
            else:self.own(root/'providers/reader.vive',self.inputs['provider_utf8'].encode('utf-8'))
        for registered in self.registered:
            actor=json.loads(registered);self.own(Path(actor['request_path']),request_bytes(actor['request']))
        self.case_current=case_stamp();self.report['initial_case_state']=deepcopy(self.case_current)
        for path,stamp in self.created_case_files.items():same(self.case_current[str(path)],dict(kind='file',**stamp),'owned input identity changed during staging')
        for path,stamp in self.created_aliases.items():same(self.case_current[path],stamp,'owned alias changed during staging')
        # All initial literals/modes/targets are checked against the independent packet.
        for root in self.inputs['roots']:
            for row in root['initial']:
                actual=self.case_current[row['path']]
                if row['kind']=='regular':exact(actual,row);require(stat.S_IMODE(actual['identity'][-1])==int(row['mode'],8),'initial input mode')
                else:same([actual['target'],actual['canonical']], [row['target'],row['canonical']],'initial selected alias')
        self.process=load(ROOT/PROCESS['path'],process_raw,'_late_process')
        self.report.update(planned=[json.loads(r)for r in self.registered],status='ready');self.guard('before-first-worker')

    def invoke(self,index,actor):
        same(actor,fixed_actor(index,self.installations),'immutable actor argv/request')
        require(len(self.report['actors'])==index,'sixteen immutable actor order')
        if actor['kind']=='fault':
            previous=self.report['actors'][-1]
            require(previous['pair']==actor['pair'] and previous['kind']=='healthy' and previous['validated']is True,'adjacent validated healthy required')
        self.guard('before:'+str(index));row=deepcopy(actor);row.update(outcome='attempted',validated=False)
        self.report['actors'].append(row);self.save();directory=self.out/'workers'/str(index).zfill(2);directory.mkdir(mode=0o700)
        try:
            result=self.process.run_process(actor['argv'],cwd=actor['cwd'],env=actor['environment'],timeout=actor['timeout'],binary=True)
        except BaseException as error:
            row['outcome']=type(error).__name__;self.failure('process:'+str(index),error)
            for channel in('stdout','stderr'):
                try:self.own(directory/(channel+'.bin'),getattr(error,channel,b'')or b'')
                except BaseException as secondary:self.failure('retain-error:'+channel,secondary)
            raise
        for channel in('stdout','stderr'):self.own(directory/(channel+'.bin'),getattr(result,channel))
        row.update(outcome='completed',returncode=result.returncode);self.report['workers_completed']+=1
        mode=self.report['modes'][str(actor['mode'])];mode['completed']+=1;self.save()
        before=deepcopy(self.case_current);self.guard('after:'+str(index),transition=actor)
        row['case_before']={k:v for k,v in before.items()if Path(k).is_relative_to(Path(actor['root']))}
        row['case_after']={k:v for k,v in self.case_current.items()if Path(k).is_relative_to(Path(actor['root']))};self.save()
        facts=self.reader.receive(actor['id'],sent_request=actor['request'],returncode=result.returncode,stdout=result.stdout,stderr=result.stderr)
        if actor['kind']=='healthy':
            count=self.strict(result.stdout)['result']['dependencies']['query']['checked_queries']
            require(type(count)is int and count==2 and type(facts)is dict,'healthy validated facts/query count')
            self.report['healthy_reported_queries']+=count;mode['healthy_reported_queries']+=count
            row['facts_blob']=blob(request_bytes(facts)[:-1])
        else:require(facts is None,'fault exposes no facts')
        row['validated']=True;self.report['workers_validated']+=1;self.report[actor['kind']]+=1
        mode['validated']+=1;mode[actor['kind']]+=1;self.save()

    def run(self):
        for index,registered in enumerate(self.registered):self.invoke(index,json.loads(registered))
        same([self.report[k]for k in('workers_completed','workers_validated','healthy','fault','healthy_reported_queries')],[16,16,8,8,16],'complete sixteen cohort')
        for mode in self.report['modes'].values():same(mode,dict(completed=8,validated=8,healthy=4,fault=4,healthy_reported_queries=8),'complete per-mode counts')
        self.guard('final');self.report['status']='passed-sixteen-late-origin-workers';self.save()


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--root',type=Path,required=True)
    parser.add_argument('--source-revision',required=True);parser.add_argument('--artifacts',type=Path,required=True)
    controller=Controller(parser.parse_args())
    try:controller.preflight();controller.run()
    except BaseException as error:controller.failure('controller',error)
    finally:
        try:controller.guard('finally')
        except BaseException as error:controller.failure('final-guard',error)
    require(controller.report['status']=='passed-sixteen-late-origin-workers' and not controller.report['failures'],'qualification failed; preserve first streams')


if __name__=='__main__':main()
