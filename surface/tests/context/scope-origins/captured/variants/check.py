#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Fixed twelve paired variant workers. Source only; Root selector is pending."""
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
PUBLIC = 'surface/tests/context/scope-origins/captured/'
HERE = PUBLIC + 'variants/'
ROOT_SELECTION = dict(
    git='7a005a7f1376e374d783f8aef1b402b68662d52c',
    path='surface/tests/context/scope-origins/captured/variants/execution-selection.json',
    bytes=4990, blob='711c5f65b89abef868565d486dee4ff3cec5cc68',
)
PACKET = '46cc118a007ea80d7441b9b8a3370b8d8bc7ea2f'
CASE_ROOT = '/tmp/vive-origin-trusted-variants-20261107-01'
VARIANTS = ('N04-absolute-label', 'N04-omitted-trace', 'N08-closed-session')
INSTALLATIONS = ('healthy', *VARIANTS)
ANCHORS = ('before/worker/2', 'shadow/run/5', 'before/worker/2')
IDENTITIES = dict(zip(INSTALLATIONS, ('622f67a3d9ad2bbf0f78f991c9ff9ee428f93f75',
    '90b33ecdcd65ae60e35b954f6c0859d52b08ad60', 'bff853a9f59061cfd212efc58fd2d2f75e6e685e',
    'ff35b3d558b8ec6c78cc6789d932943520c564e6')))
PROCESS = dict(git='fb8bf7aebac174bc1d93c6fa748238e9a820ce58',
    path='surface/tests/cross_layer/linux_processes.py', bytes=4686,
    blob='ac4b2db41d7bb290bc9c78144357560458f64e59')
PROCESS_APPROVAL = dict(git='9f0965290b976fcf078c164bea7a1db35812a1ff',
    path='surface/tests/cross_layer/process-smoke/approval.json', bytes=2076,
    blob='f3b1d26cf8ffc257fed68ca4a40b4d8d8edf37c7')
RUNTIME = dict(git='91018afd83d47c70610454e6e961c6d5bd267aed', path=PUBLIC + 'runtime-selection.json',
    bytes=4857, blob='e075bb250e9d4d690d1dba2461a3d4c7704c2039')
RECEIVER = dict(git='3a8386c176ca3f2175848edc32a115514e90bf8b', path=HERE + 'receiver.py',
    bytes=9096, blob='ea42f7d4ad48ea037c0d6df8c837d7dbd7fecfe7')
RECIPES = {
    'healthy': dict(git='cac427124d108c63186d4c3981f0f89092243b56', path=PUBLIC + 'installation.py',
        bytes=7224, blob='0ff601574828a3aaf14887a51ef868c205c5826f'),
    'variants': dict(git='b9080f6f515b00d686b8f7a16069bbf5192f1f85', path=HERE + 'installation.py',
        bytes=9921, blob='1ba17b8a15638775732f5f9f63b3ddd09bcd1dcc')}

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


def selected():
    require(ROOT_SELECTION is not None, 'Root execution selection pending')
    require(type(ROOT_SELECTION) is dict and set(ROOT_SELECTION) == {'git', 'path', 'bytes', 'blob'}, 'closed Root selector')
    return deepcopy(ROOT_SELECTION)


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


def source_targets(positives):
    rows = [row['original_full_record']['source'] for row in positives['records']]
    rows.append(positives['provider_full_literal']['source'])
    targets = ('pair/source.vive', 'shadow.vive', 'providers/reader.vive')
    require(len(rows) == 3, 'three fixed source rows')
    for target, row in zip(targets, rows):
        require(row['requested'] == '$CASE_ROOT/' + target, 'fixed source target association')
    return list(zip(targets, rows))


def query_path(root, selected, expected):
    path = root / expected['path']
    same([selected['path'],selected['bytes'],selected['blob']],
         [str(path),expected['bytes'],expected['blob']], 'historical query path/object association')
    return path


def fixed_slot(index):
    """Independent literal actor order; never trust the report's own plan row."""
    require(type(index) is int and 0 <= index < 12, 'twelve-worker bound')
    pair = index % 6 // 2
    return dict(index=index, mode=index // 6, variant=VARIANTS[pair], anchor=ANCHORS[pair],
                kind='healthy' if index % 2 == 0 else 'fault')


class Controller:
    def __init__(self, args):
        selected()  # Refuse before signal initialization, files, Git or threads.
        initialize_sigchld()  # Owned standalone runner; no external/later reaper.
        self.root = args.root.resolve(strict=True); self.head = args.source_revision
        require(self.root == args.root and len(self.head) == 40
                and all(c in '0123456789abcdef' for c in self.head), 'fixed root/revision')
        self.out = args.artifacts.absolute(); self.case_root = Path(CASE_ROOT)
        require(self.out == self.out.resolve() and self.out.is_relative_to(self.root / '.local/object-model-research')
                and not self.out.exists() and not self.out.is_symlink(), 'fresh owned report root')
        self.out.mkdir(mode=0o700); self.protected = {}; self.external = {}; self.installations = {}
        self.report = dict(schema='trusted-origin-variant-controller/1', status='preparing', source_revision=self.head,
            inputs=[], files=[], actors=[], guards=[], failures=[], first_failure=None, workers_completed=0,
            workers_validated=0, healthy=0, fault=0, reported_checked_queries=0,
            predicted_snapshot_invocations=0, predicted_child_attempts=0, observed_inner_query_count=None,
            modes={str(m):dict(completed=0, validated=0, healthy=0, fault=0, reported_queries=0) for m in (0,1)})
        self.save()

    def save(self):
        pending = self.out / 'report.tmp'; pending.write_bytes(json.dumps(self.report, indent=2).encode() + b'\n')
        pending.replace(self.out / 'report.json')

    def failure(self, stage, error):
        item = dict(stage=stage, type=type(error).__name__, message=str(error))
        if self.report['first_failure'] is None:self.report['first_failure'] = deepcopy(item)
        self.report['failures'].append(item); self.report['status'] = 'failed-trusted-variants'; self.save()

    def git(self, *args):
        done = subprocess.run(['git', *args], cwd=self.root, capture_output=True, timeout=60)
        require(done.returncode == 0 and done.stderr == b'', 'read-only Git failed'); return done.stdout

    def protect(self, path, expected=None):
        stamp, raw = inspect_file(path, retain=True)
        if expected is not None:exact(stamp, expected)
        self.protected[path] = stamp
        return raw

    def source(self, record):
        require(set(record) == {'git','path','bytes','blob'}, 'closed source selector')
        raw = self.git('show', record['git'] + ':' + record['path'])
        exact(dict(bytes=len(raw),blob=blob(raw)), record)
        require(self.protect(self.root / record['path'], record) == raw, 'current selected source changed')
        self.report['inputs'].append(deepcopy(record)); return raw

    def own(self, path, raw):
        require(type(raw) is bytes and path == path.resolve()
                and (path.is_relative_to(self.out) or path.is_relative_to(self.case_root))
                and not path.exists() and not path.is_symlink(), 'foreign/preexisting owned file')
        path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        flags = os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_CLOEXEC|getattr(os,'O_NOFOLLOW',0)
        with os.fdopen(os.open(path, flags, 0o600), 'wb') as stream:stream.write(raw)
        require(self.protect(path) == raw, 'owned bytes changed')
        self.report['files'].append(dict(path=str(path), **self.protected[path]))

    def guard(self, label, *, full=False):
        require(self.git('rev-parse','HEAD').decode().strip() == self.head, 'HEAD changed')
        require(self.git('diff','--no-ext-diff','--exit-code','HEAD','--') == b''
                and self.git('ls-files','--others','--exclude-standard') == b'', 'source changed/untracked')
        if hasattr(self,'namespace_before'):
            require(self.namespace() == self.namespace_before, 'source namespace/cache changed')
        for path, stamp in self.protected.items():require(inspect_file(path)[0] == stamp, 'protected bytes/identity changed')
        for path, stamp in self.external.items():
            require(path == path.resolve(strict=True) and not path.is_symlink()
                    and identity(path.stat()) == stamp['identity'], 'external canonical identity changed')
            if full:require(inspect_file(path)[0] == stamp, 'external bytes changed')
        if hasattr(self,'interpreter_link'):
            logical, stamp = self.interpreter_link
            require(identity(logical.lstat()) == stamp and str(logical.resolve(strict=True)) == self.runtime['interpreter']['canonical'], 'interpreter association changed')
        if hasattr(self,'controller_python'):
            same(running_python_association(sys.executable,Path(self.runtime['interpreter']['canonical'])),
                 self.controller_python,'running controller Python association changed')
        for row in self.installations.values():require(tree_stamp(row['directory']) == row['stamp'], 'read-only installation changed')
        self.report['guards'].append(dict(label=label,full=full)); self.save()

    def namespace(self):
        return {name:tree_stamp(self.root/name) for name in ('surface/compiler','surface/tools','surface/__pycache__')}

    def verify_installation(self, name, offered, recipe):
        require(set(offered) == {'directory','files'}, 'closed installation selection')
        directory = Path(offered['directory']); names = {'profile.json','bundle.json','manifest.json','approval.json','captured_loader.py'}
        require(directory == directory.resolve(strict=True) and directory.is_dir() and set(offered['files']) == names
                and {p.name for p in directory.iterdir()} == names, 'exact installation namespace')
        raw = {file:self.protect(directory/file, offered['files'][file]) for file in sorted(names)}
        profile,bundle,manifest = (json.loads(raw[key]) for key in ('profile.json','bundle.json','manifest.json'))
        if name == 'healthy':
            approval,_,approval_raw = recipe.approved(self.root); recipe.verify_offered_profile(self.root,profile)
        else:
            approval,_,approval_raw = recipe.approved(self.root,name); recipe.verify_offered_profile(self.root,name,profile)
        require(raw['approval.json'] == approval_raw and blob(raw['captured_loader.py']) == approval['bootstrap']['blob'], 'installation approval/bootstrap')
        canonical_profile = json.dumps(profile,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()
        require(blob(canonical_profile) == IDENTITIES[name], 'fixed profile identity')
        require(set(bundle) == {'schema','members'} and bundle['schema'] == 'vive-captured-bundle/1'
                and len(bundle['members']) == len(approval['members']) == 43, 'bundle43')
        total = 0
        for member, member_approval in zip(bundle['members'],approval['members']):
            require(set(member) == {'module','source_b64'} and member['module'] == member_approval['module'], 'bundle member/order')
            decoded = base64.b64decode(member['source_b64'],validate=True)
            exact(dict(bytes=len(decoded),blob=blob(decoded)),member_approval); total += len(decoded)
        same([manifest['installation'],manifest['member_count'],manifest['source_bytes']], [IDENTITIES[name],43,total], 'manifest identity/count')
        require(total == approval['source_bytes'], 'source bytes differ')
        self.installations[name] = dict(directory=directory,stamp=tree_stamp(directory))

    def expected_actor(self, index):
        actor = fixed_slot(index); mode=actor['mode']; name='healthy' if actor['kind']=='healthy' else actor['variant']
        installed = self.installations[name]['directory']; directory = self.out/'workers'/str(index).zfill(2)
        actor.update(argv=['/usr/sbin/python3','-I','-S','-B',*(['-O'] if mode else []),
            str(installed/'captured_loader.py'),str(installed/'profile.json'),str(installed/'bundle.json'),str(directory/'request.json')],
            cwd=str(self.root),environment={'PATH':'/usr/sbin:/usr/bin:/bin','LC_ALL':'C.UTF-8','TZ':'UTC'},timeout=600)
        return actor

    def preflight(self):
        require(Path(__file__).resolve() == self.root/HERE/'check.py', 'promote reviewed controller first')
        self.guard('initial',full=True)
        require(self.git('rev-parse',self.head+':surface/compiler').decode().strip() == '2952ec757b32dd4400be848c45574ddafba72345', 'compiler changed')
        own_raw=self.git('show',self.head+':'+HERE+'check.py')
        require(self.protect(self.root/HERE/'check.py')==own_raw,'maintained controller source changed')
        authority = json.loads(self.source(selected()))
        require(set(authority) == {'schema','artifacts','case_root','process_approval','interpreter','query','installations'}
                and authority['schema'] == 'Root-trusted-origin-variant-execution/1'
                and authority['artifacts'] == str(self.out) and authority['case_root'] == CASE_ROOT, 'fixed Root execution selection')
        require(set(authority['installations']) == set(INSTALLATIONS), 'four fixed installation selections')
        self.runtime = json.loads(self.source(RUNTIME))
        identities = self.source(dict(git='f35ea7bc7abde3e5be81272e723cff0832e41cf5',path=HERE+'identities.json',bytes=2001,blob='293005d09872ba50f1e5ce9a33b249552eccf31c'))
        self.report['profile_selection_blob'] = blob(identities)
        self.cases = json.loads(self.source(dict(git=PACKET,path=HERE+'CASES.json',bytes=32805,blob='4897e77db04fb7a5d2892bc23023df2e2b189317')))
        self.positives = json.loads(self.source(dict(git=PACKET,path=HERE+'POSITIVES.json',bytes=92969,blob='7be2a6df33581d7c2fd7f9133f7df1064dbf75b4')))
        for name,size,digest in [('VALIDATION.json',1029,'4b560cd160c4720d96e8edd16a6902043e725b82'),('FREEZE.json',1655,'a5d6691771fcf775734f82a84e4c5d482f6636b1')]:
            self.source(dict(git=PACKET,path=HERE+name,bytes=size,blob=digest))
        self.receiver=load(self.root/RECEIVER['path'],self.source(RECEIVER),'_variant_controller_receiver').Receiver(self.root)
        recipes={name:load(self.root/row['path'],self.source(row),'_variant_recipe_'+name) for name,row in RECIPES.items()}
        same(authority['process_approval'],PROCESS_APPROVAL,'fixed Root OS approval selector')
        approval=json.loads(self.source(PROCESS_APPROVAL))
        require(approval['schema']=='Root-Linux-process-OS-approval/1', 'Root process OS approval pending')
        same(approval['helper'],PROCESS,'fixed Linux helper approval')
        same([approval['actual_OS_smoke']['completed_actors'],approval['actual_OS_smoke']['actual_exit']],[6,0],'actual six-case OS approval')
        self.process=load(self.root/PROCESS['path'],self.source(PROCESS),'_variant_controller_process')
        for name in INSTALLATIONS:self.verify_installation(name,authority['installations'][name],recipes['healthy' if name=='healthy' else 'variants'])
        interpreter=authority['interpreter']; selected_interpreter=self.runtime['interpreter']
        for key in ('invocation','canonical','bytes','blob'):same(interpreter[key],selected_interpreter[key],'selected interpreter')
        logical=Path(interpreter['invocation']); target=Path(interpreter['canonical']); stamp,_=inspect_file(target)
        exact(stamp,interpreter); same(stamp['identity'],interpreter['identity'],'interpreter identity')
        same(identity(logical.lstat()),interpreter['logical_identity'],'interpreter logical identity')
        require(logical.resolve(strict=True)==target and os.access(logical,os.X_OK),'interpreter executable/link')
        self.interpreter_link=(logical,identity(logical.lstat())); self.external[target]=stamp
        # Controller may have another logical alias, but only of this same
        # selected canonical byte image. The external target guard covers both.
        self.controller_python=running_python_association(sys.executable,target)
        self.report['controller_python']=deepcopy(self.controller_python)
        require(set(authority['query']) == {'artifact','build_record'}, 'complete historical query/owner')
        for kind in ('artifact','build_record'):
            row=authority['query'][kind]; expected=self.runtime['query'][kind]; path=query_path(self.root,row,expected)
            stamp,_=inspect_file(path)
            exact(stamp,expected); same(stamp['identity'],row['identity'],'query/owner identity'); exact(stamp,row); self.external[path]=stamp
        self.namespace_before=self.namespace()
        require(self.case_root==self.case_root.resolve() and not self.case_root.exists() and not self.case_root.is_symlink(),'fresh fixed case root')
        self.case_root.mkdir(mode=0o700)
        for relative,row in source_targets(self.positives):
            raw=self.git('show',row['git']+':'+row['path']); exact(dict(bytes=len(raw),blob=blob(raw)),row)
            self.own(self.case_root/relative,raw)
        self.plan=[self.expected_actor(index) for index in range(12)]
        for index,row in enumerate(self.cases['actor_order']):
            slot=fixed_slot(index); same([row['mode'],row['kind'],row['pair'],row['anchor']],[slot['mode'],slot['kind'],slot['variant'],slot['anchor']],'independent frozen packet order')
        self.report.update(status='ready',planned=deepcopy(self.plan),source_predictions=dict(snapshot_invocations=20,child_attempts=18,healthy_reported_queries=12))
        self.guard('before-first-worker',full=True)

    def invoke(self, index, actor, request):
        same(actor,self.expected_actor(index),'independent exact argv/order')
        same(request,self.receiver.expected_request(fixed_slot(index)['variant']),'independent request association')
        require(len(self.report['actors'])==index,'registered worker count/order')
        if actor['kind']=='fault':
            previous=self.report['actors'][-1]; expected=self.expected_actor(index-1)
            same({key:previous[key] for key in expected},expected,'immediate healthy predecessor identity')
            require(previous['validated'] is True and previous['outcome']=='completed','healthy must immediately precede fault')
        directory=self.out/'workers'/str(index).zfill(2); self.own(directory/'request.json',request_bytes(request))
        self.guard('before:'+str(index)); actor=deepcopy(actor); actor.update(outcome='attempted',validated=False)
        self.report['actors'].append(actor); self.save()
        try:
            result=self.process.run_process(actor['argv'],cwd=actor['cwd'],env=actor['environment'],timeout=actor['timeout'],binary=True)
        except BaseException as error:
            actor['outcome']=type(error).__name__
            self.failure('process:'+str(index),error)
            for channel in ('stdout','stderr'):
                try:self.own(directory/(channel+'.bin'),getattr(error,channel,b'') or b'')
                except BaseException as secondary:self.failure('retain-error:'+channel,secondary)
            raise
        for channel in ('stdout','stderr'):self.own(directory/(channel+'.bin'),getattr(result,channel))
        actor.update(outcome='completed',returncode=result.returncode); self.report['workers_completed']+=1
        self.report['modes'][str(actor['mode'])]['completed']+=1; self.save(); self.guard('after:'+str(index))
        value=self.receiver.receive(actor['variant'],actor['mode'],actor['kind'],sent_request=request,returncode=result.returncode,stdout=result.stdout,stderr=result.stderr)
        actor['validated']=True; self.report['workers_validated']+=1; self.report[actor['kind']]+=1
        mode=self.report['modes'][str(actor['mode'])]; mode['validated']+=1; mode[actor['kind']]+=1
        self.report['predicted_child_attempts']+=2 if actor['kind']=='healthy' else 1
        self.report['predicted_snapshot_invocations']+=2 if actor['kind']=='healthy' or actor['variant']=='N08-closed-session' else 1
        if actor['kind']=='healthy':
            count=value['result']['dependencies']['query']['checked_queries']; require(type(count)is int and count==2,'healthy reported query count')
            self.report['reported_checked_queries']+=count; mode['reported_queries']+=count
        self.save()

    def run(self):
        for index in range(12):
            actor=deepcopy(self.plan[index]); request=self.receiver.expected_request(fixed_slot(index)['variant'])
            self.invoke(index,actor,request)
        same([self.report[k] for k in ('workers_completed','workers_validated','healthy','fault','predicted_snapshot_invocations','predicted_child_attempts','reported_checked_queries')],[12,12,6,6,20,18,12],'complete selected cohort')
        for mode in self.report['modes'].values():same(mode,dict(completed=6,validated=6,healthy=3,fault=3,reported_queries=6),'mode counts')
        self.guard('final',full=True); self.report['status']='passed-twelve-trusted-origin-workers'; self.save()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,required=True); parser.add_argument('--source-revision',required=True)
    parser.add_argument('--artifacts',type=Path,required=True); args=parser.parse_args(); controller=Controller(args)
    try:controller.preflight(); controller.run()
    except BaseException as error:controller.failure('controller',error)
    finally:
        try:controller.guard('finally',full=True)
        except BaseException as error:controller.failure('final-guard',error)
    require(controller.report['status']=='passed-twelve-trusted-origin-workers' and not controller.report['failures'],'qualification failed; preserve first streams')


if __name__=='__main__':main()
