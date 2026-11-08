# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Fake process/data controls only; never import a helper, recipe or language."""
import ast
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import stat
import sys
from types import SimpleNamespace

HERE=Path(__file__).resolve().parent
MANUAL=Path('surface/tests/context/scope-origins/captured/n07/healthy')


def main():
    forbidden=dict(process=0,language=0,network=0,write=0)
    def audit(event,args):
        category=None
        if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn','os.kill','os.killpg') or event.startswith('os.exec'):category='process'
        elif event=='import' and args[0].split('.')[0] in ('surface','compiler','subprocess','threading'):category='language'
        elif event.startswith('socket.'):category='network'
        elif event=='open' and type(args[1]) is str and any(x in args[1] for x in 'wax+'):category='write'
        if category:forbidden[category]+=1;raise RuntimeError('pure fake data only')
    sys.dont_write_bytecode=True;sys.addaudithook(audit)
    source_raw=(HERE/'check.py').read_bytes();tree=ast.parse(source_raw)
    nodes=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef,ast.Assign))]
    signal_calls=[]
    fake_signal=SimpleNamespace(SIGCHLD=17,SIG_DFL=0,signal=lambda *args:signal_calls.append(args))
    fake_sys=SimpleNamespace(dont_write_bytecode=True,platform='linux',implementation=SimpleNamespace(name='cpython'),version_info=(3,12,7),executable='/caller/python3')
    env=dict(Path=Path,deepcopy=deepcopy,hashlib=hashlib,json=json,stat=stat,sys=fake_sys,signal=fake_signal)
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'<N07-controller-source>','exec'),env)
    C=env['Controller'];same=env['same'];require=env['require'];fixed=env['fixed_actor'];results=[]
    def accepted(name,operation):
        operation();results.append(dict(control=name,outcome='accepted'))
    def refused(name,operation,reason):
        try:operation()
        except ValueError as error:
            if str(error)!=reason:raise ValueError(name+': '+str(error)) from error
        else:raise ValueError('accepted negative '+name)
        results.append(dict(control=name,outcome='refused',reason=reason))
    class Untouchable:
        def __getattribute__(self,name):raise RuntimeError('pending selector touched args')
    original_selection=env['ROOT_SELECTION'];env['ROOT_SELECTION']=None
    refused('pending-selector-before-side-effects',lambda:C(Untouchable()),'Root execution selection pending')
    same(signal_calls,[],'pending selector reset signals')
    env['ROOT_SELECTION']=original_selection
    accepted('owned-signal-reset-fake-only',env['initialize_sigchld']);same(signal_calls,[(17,0)],'signal reset not recorded')
    rows=json.loads((MANUAL/'INPUTS.json').read_text())['actors']
    wires={r['actor']:r for r in json.loads((MANUAL/'EXPECTED-W.json').read_text())['actors']}
    for i,row in enumerate(rows):
        actor=fixed(i)
        for key in ('id','state','mode','argv','cwd','environment','request_path'):same(actor[key],row[key],'literal actor/manual association')
        same(actor['request'],row['request_json'],'literal request/manual association')
        same(env['blob'](env['request_bytes'](actor['request'])),row['request_blob'],'exact request wire')
        accepted('literal-'+actor['id'],lambda:None)
    for index in (True,-1,4):refused('index-'+str(index),lambda i=index:fixed(i),'four-worker bound')
    # Independent pathlib parents=True model: recursive calls use default0777,
    # not the leaf's explicit mode (CPython3.12 pathlib.py1306..1317).
    directories={'/case':0o700};created=[]
    class FakeDir:
        def __init__(self,name):self.name=name
        def __truediv__(self,name):return FakeDir(self.name+'/'+name)
        @property
        def parent(self):return FakeDir(self.name.rsplit('/',1)[0] or '/')
        def mkdir(self,mode=0o777,parents=False,exist_ok=False):
            if self.name in directories:
                if not exist_ok:raise FileExistsError(self.name)
                return
            if self.parent.name not in directories:
                if not parents:raise FileNotFoundError(self.parent.name)
                self.parent.mkdir(parents=True,exist_ok=True)
                self.mkdir(mode,parents=False,exist_ok=exist_ok);return
            directories[self.name]=mode & ~0o022;created.append((self.name,directories[self.name]))
    # V1's implicit intermediate A is observably0755 in this independent model.
    FakeDir('/case/A/pair').mkdir(mode=0o700,parents=True,exist_ok=True)
    same(directories['/case/A'],0o755,'recursive parent must use default mode')
    accepted('reproduced-v1-recursive-parent0755',lambda:None)
    directories.clear();directories['/case']=0o700;created.clear()
    original_case=env['CASE_ROOT'];env['CASE_ROOT']=FakeDir('/case')
    accepted('v2-explicit0700-case-components',env['create_case_directories'])
    same(len(created),8,'eight fresh named case components')
    require(all(mode==0o700 for path,mode in created),'explicit case mode differs under022')
    for state in ('A','B'):
        for name in ('pair','providers','requests'):
            FakeDir('/case/'+state+'/'+name).mkdir(mode=0o700,parents=True,exist_ok=True)
    same(len(created),8,'own leaf creation added unknown intermediate')
    before=deepcopy(directories)
    try:env['create_case_directories']()
    except FileExistsError:pass
    else:raise ValueError('existing case component accepted')
    same(directories,before,'existing directory mode mutated')
    accepted('existing-case-refused-without-chmod',lambda:None)
    env['CASE_ROOT']=original_case
    # Exercise the actual narrow preflight gate against independent Root data.
    parent=json.loads((HERE/'PARENT-SOURCE.json').read_text())
    controller_node=next(n for n in tree.body if isinstance(n,ast.ClassDef) and n.name=='Controller')
    preflight=next(n for n in controller_node.body if isinstance(n,ast.FunctionDef) and n.name=='preflight')
    gate=next(n for n in preflight.body if isinstance(n,ast.Expr) and isinstance(n.value,ast.Call)
              and len(n.value.args)==2 and isinstance(n.value.args[1],ast.Constant)
              and n.value.args[1].value=='reviewed parent compiler differs')
    gate_code=compile(ast.Module(body=[gate],type_ignores=[]),'<parent-source-gate>','exec')
    head='b'*40
    def gate_check(anchor,current):
        mapping={parent['published_git']+':surface/compiler':anchor,head+':surface/compiler':current}
        env['self']=SimpleNamespace(head=head,git=lambda *args:mapping[args[1]].encode()+b'\n')
        exec(gate_code,env)
    accepted('approved-current-parent-source',lambda:gate_check(parent['compiler_tree'],parent['compiler_tree']))
    refused('old-parent-tree',lambda:gate_check(parent['compiler_tree'],parent['baseline_compiler_tree']),'reviewed parent compiler differs')
    refused('unknown-selfconsistent-parent-tree',lambda:gate_check('f'*40,'f'*40),'reviewed parent compiler differs')
    refused('wrong-approval-anchor',lambda:gate_check(parent['baseline_compiler_tree'],parent['compiler_tree']),'reviewed parent compiler differs')
    # Fake only: two logical aliases may denote the selected canonical image.
    original_path=env['Path'];target=Path('/approved/python');revision=[1];wrong=[False]
    def status(mode=stat.S_IFLNK|0o777,epoch=1):
        return SimpleNamespace(st_dev=1,st_ino=2,st_size=3,st_mtime_ns=4,st_ctime_ns=epoch,st_mode=mode)
    class PythonAlias:
        def __init__(self,value):self.value=value
        def is_absolute(self):return True
        def resolve(self,strict=False):return Path('/wrong/python') if wrong[0] else target
        def lstat(self):return status(epoch=revision[0])
        def __str__(self):return self.value
    env['Path']=PythonAlias
    association=env['running_python_association']('/caller/python3',target)
    accepted('different-logical-alias-same-image',lambda:env['running_python_association']('/another/python3',target))
    wrong[0]=True
    refused('caller-other-image',lambda:env['running_python_association']('/caller/python3',target),'running controller Python image differs')
    wrong[0]=False;revision[0]=2
    refused('caller-link-identity-changed',lambda:same(env['running_python_association']('/caller/python3',target),association,'caller changed'),'caller changed')
    env['Path']=original_path
    # The alias itself is not exempted from guards; only its exact two targets are admitted.
    link_target=['A.vive'];changed=[False];mode=[stat.S_IFLNK|0o777]
    env['os']=SimpleNamespace(readlink=lambda p:link_target[0])
    class Alias:
        parent=env['CASE_ROOT']/'A/providers'
        def __init__(self):self.calls=0
        def lstat(self):
            self.calls+=1;return status(mode=mode[0],epoch=2 if changed[0] and self.calls>1 else 1)
        def resolve(self,strict=False):return self.parent/link_target[0]
    accepted('static-A-alias',lambda:env['inspect_alias'](Alias(),'A.vive'))
    link_target[0]='B.vive';refused('equal-byte-retarget',lambda:env['inspect_alias'](Alias(),'A.vive'),'healthy alias target/identity changed')
    link_target[0]='A.vive';changed[0]=True
    refused('alias-lstat-changed',lambda:env['inspect_alias'](Alias(),'A.vive'),'healthy alias target/identity changed')
    changed[0]=False;mode[0]=stat.S_IFREG|0o600
    refused('alias-replaced-regular',lambda:env['inspect_alias'](Alias(),'A.vive'),'healthy alias target/identity changed')
    # Real guard method against fake current source/installation/case stamps.
    guarded=C.__new__(C);guarded.head='a'*40;guarded.report=dict(guards=[]);guarded.save=lambda:None
    guarded.git=lambda *a:guarded.head.encode() if a[0]=='rev-parse' else b''
    guarded.protected={Path('/owned/source'):dict(bytes=1,blob='a',identity=[1])};guarded.external={}
    current_file=[deepcopy(guarded.protected[Path('/owned/source')])]
    env['inspect_file']=lambda path,**kw:(deepcopy(current_file[0]),None)
    guarded.namespace_before=dict(source='fixed');guarded.namespace=lambda:dict(source='fixed')
    guarded.installation_before=dict(installed='fixed');env['tree_stamp']=lambda path:dict(installed='fixed')
    baseline=dict(A=dict(bytes=1091,identity=[1]),B=dict(bytes=1091,identity=[2]),alias=dict(target='A.vive',identity=[3]))
    current_case=[deepcopy(baseline)];guarded.case_before=deepcopy(baseline);env['case_stamp']=lambda:deepcopy(current_case[0])
    accepted('unchanged-byte-identity-guard',lambda:guarded.guard('healthy'))
    # Root's independently reproduced index-only fault: WT equals HEAD, but
    # staged content differs. Both old v2 probes are empty; porcelain is MM.
    git_state={'dirty_index':True,'porcelain':b'MM control.txt\n'}
    probes=[]
    def guard_git(*args):
        probes.append(args)
        if args==('rev-parse','HEAD'):return guarded.head.encode()
        if args==('status','--porcelain','--untracked-files=all'):return git_state['porcelain']
        if args==('diff','--no-ext-diff','--exit-code','HEAD','--'):return b''
        if args==('ls-files','--others','--exclude-standard'):return b''
        raise ValueError('unexpected fake Git probe')
    guarded.git=guard_git
    require(guard_git('diff','--no-ext-diff','--exit-code','HEAD','--')==b''
            and guard_git('ls-files','--others','--exclude-standard')==b'',
            'Root counterexample must pass both v2 probes')
    refused('clean-WT-dirty-index-refused',lambda:guarded.guard('index-divergence'),
            'tracked source/index/untracked state changed')
    require(('status','--porcelain','--untracked-files=all') in probes,'full status guard not used')
    git_state['dirty_index']=False;git_state['porcelain']=b''
    accepted('clean-index-adjacent-positive',lambda:guarded.guard('clean-index'))
    for key in ('A','B','alias'):
        current_case[0]=deepcopy(baseline);current_case[0][key]['identity']=[99]
        refused('guard-'+key,lambda:guarded.guard('changed'),'healthy case changed')
    current_case[0]=deepcopy(baseline);current_case[0]['extra']=dict(bytes=1091)
    refused('guard-extra-equal-file',lambda:guarded.guard('extra'),'healthy case changed')
    current_case[0]=deepcopy(baseline);current_file[0]['blob']='changed'
    refused('guard-owned-bytes',lambda:guarded.guard('bytes'),'protected bytes/identity changed')
    current_file[0]=deepcopy(guarded.protected[Path('/owned/source')])
    accepted('guard-after-controls',lambda:guarded.guard('healthy-again'))
    # Fake receiver boundary: it checks exact independent manual W and request.
    class Reader:
        def expected_request(self,actor):return deepcopy(next(r['request_json'] for r in rows if r['id']==actor))
        def receive(self,actor,*,sent_request,returncode,stdout,stderr):
            same(sent_request,self.expected_request(actor),'fake request association')
            require(type(returncode) is int and returncode==0 and stderr==b'','fake receiver process failure')
            require(stdout==env['request_bytes'](wires[actor]['W']),'fake complete manual W differs')
            return deepcopy(wires[actor]['W']['result']['facts'])
    def fake_controller(fail_index=None,bad_rc=False):
        c=C.__new__(C);c.out=Path('/fake-owned-report');c.reader=Reader();c.receipts={};c.events=[]
        c.report=dict(actors=[],guards=[],failures=[],first_failure=None,workers_completed=0,workers_validated=0,worker_reported_queries=0,
            modes={str(m):dict(completed=0,validated=0,reported_queries=0) for m in (0,1)})
        c.registered=tuple(env['request_bytes'](fixed(i)) for i in range(4))
        c.save=lambda:None;c.guard=lambda label:c.events.append(label)
        c.own=lambda path,raw:c.receipts.__setitem__(str(path),raw)
        calls=[]
        def launch(argv,**kwargs):
            index=len(calls);actor=fixed(index);same(argv,actor['argv'],'fake argv');same(kwargs,dict(cwd=actor['cwd'],env=actor['environment'],timeout=600,binary=True),'fake transport options')
            calls.append(deepcopy(actor))
            if index==fail_index:
                error=TimeoutError('fake deadline');error.stdout=b'partial';error.stderr=b'deadline';raise error
            return SimpleNamespace(returncode=1 if bad_rc else 0,stdout=env['request_bytes'](wires[actor['id']]['W']),stderr=b'')
        c.process=SimpleNamespace(run_process=launch);return c,calls
    c,calls=fake_controller();accepted('four-fake-workers-exact-counts',c.run)
    same(len(calls),4,'fake process count');same(c.report['worker_reported_queries'],8,'reported query count')
    same(len(c.receipts),8,'every stdout/stderr retained')
    same([e for e in c.events if e.startswith(('before:','after:'))],['before:0','after:0','before:1','after:1','before:2','after:2','before:3','after:3'],'per-worker guards')
    c,calls=fake_controller();bad=fixed(0);bad['argv'][0]='/wrong/python'
    refused('argv-mutation-before-fake-launch',lambda:c.invoke(0,bad),'independent exact argv/request order');same(len(calls),0,'wrong argv launched')
    c,calls=fake_controller(fail_index=0)
    try:c.invoke(0,fixed(0))
    except TimeoutError:pass
    else:raise ValueError('fake timeout accepted')
    same([c.report['workers_completed'],c.report['workers_validated'],c.report['worker_reported_queries']],[0,0,0],'timeout became success')
    require(sorted(c.receipts.values())==[b'deadline',b'partial'],'timeout streams retained')
    first=deepcopy(c.report['first_failure']);c.failure('later',ValueError('secondary'));same(c.report['first_failure'],first,'first failure overwritten')
    accepted('timeout-keeps-first-failure-and-streams',lambda:None)
    c,calls=fake_controller(bad_rc=True)
    refused('completed-refusal-not-healthy',lambda:c.invoke(0,fixed(0)),'fake receiver process failure')
    same([c.report['workers_completed'],c.report['workers_validated'],c.report['worker_reported_queries']],[1,0,0],'refusal counted as healthy')
    same(len(c.receipts),2,'completed refusal streams omitted')
    if any(forbidden.values()):raise ValueError('forbidden operation attempted')
    print(json.dumps(dict(status='passed-pure-N07-controller-controls',source_blob=env['blob'](source_raw),
        positives=sum(r['outcome']=='accepted' for r in results),refusals=sum(r['outcome']=='refused' for r in results),
        fake_successful_workers=4,fake_reported_queries=8,actual_workers=0,actual_queries=0,
        forbidden=forbidden,results=results),indent=2))


if __name__=='__main__':main()
