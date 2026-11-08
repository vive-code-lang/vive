# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Draft finite controller data/fake controls; no actors or modules are imported."""
import argparse
import ast
import base64
import builtins
from contextlib import ExitStack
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
from unittest.mock import patch

SOURCE_BYTES = 34586
SOURCE_BLOB = '8cbe01e20174131cc296885a357d6bdff926db26'
ACTORS_BYTES = 36604
ACTORS_BLOB = 'd8d7340eb0746f4eb71419de23d3218461431c7e'
CONTROLS = ('N06-source-bytes','N07-import-retarget','N09-late-module-loader','N10-late-single-owner')


def require(value, reason):
    if not value:
        raise ValueError(reason)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def selected_ast(raw):
    """Extract only plain constants/definitions; no source import or top actions."""
    tree=ast.parse(raw)
    selected=[]
    for node in tree.body:
        if isinstance(node,(ast.FunctionDef,ast.ClassDef)):
            selected.append(node)
        elif isinstance(node,ast.Assign):
            # Skip the only nonconstant module action sys.dont_write_bytecode.
            if len(node.targets)==1 and isinstance(node.targets[0],ast.Name):selected.append(node)
    return ast.Module(body=selected,type_ignores=[])


def synthetic_case(actor):
    root=Path(actor['root']);source=str(root/'pair/source.vive')
    result={source:dict(kind='file',bytes=773,blob='37b0feab81b919c1cc545c903c25c3dfe1d0cb08',identity=[1,2,773,100,100,stat.S_IFREG|0o600]),
        str(root/'requests/healthy.json'):dict(kind='file',bytes=1,blob='0'*40,identity=[1,3,1,100,100,stat.S_IFREG|0o600])}
    if actor['control']=='N07-import-retarget':
        result[str(root/'providers')]=dict(kind='directory',identity=[1,10,4096,100,100,stat.S_IFDIR|0o700],names=['A.vive','B.vive','reader.vive','selected.vive'])
        for number,name in enumerate(('A.vive','B.vive','reader.vive'),20):
            result[str(root/'providers'/name)]=dict(kind='file',bytes=1091,blob='aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614',identity=[1,number,1091,100,100,stat.S_IFREG|0o600])
        result[str(root/'providers/selected.vive')]=dict(kind='symlink',target='A.vive',canonical=str(root/'providers/A.vive'),identity=[1,30,6,100,100,stat.S_IFLNK|0o777])
    return result


def selected_transition(actor,before):
    result=deepcopy(before);root=Path(actor['root'])
    if actor['control']=='N06-source-bytes':
        row=result[str(root/'pair/source.vive')];row.update(bytes=774,blob='f3bbde5857f5965ebbf0486fd9f1f171d861b716');row['identity'][2:5]=[774,200,201]
    if actor['control']=='N07-import-retarget':
        row=result[str(root/'providers/selected.vive')];row.update(target='B.vive',canonical=str(root/'providers/B.vive'));row['identity'][1]=31;row['identity'][3:5]=[200,201]
        result[str(root/'providers')]['identity'][2:5]=[8192,202,203]
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--root',type=Path,required=True);parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args();source=Path(__file__).resolve().with_name('check.py');raw=source.read_bytes()
    require(SOURCE_BYTES>0 and len(raw)==SOURCE_BYTES and blob(raw)==SOURCE_BLOB,'known sealed controller bytes required')
    packet=args.root/'surface/tests/context/scope-origins/captured/late';manual_raw=(packet/'ACTORS.json').read_bytes()
    require(len(manual_raw)==ACTORS_BYTES and blob(manual_raw)==ACTORS_BLOB,'independent actor fixture')
    manual=json.loads(manual_raw)['actors'];checks=[];observed=dict(process=0,encoder=0,source_import=0,signal=0,writes=0,network=0)
    active=False
    def deny(kind):
        def no(*unused,**unused_kw):observed[kind]+=1;raise RuntimeError('forbidden pure '+kind)
        return no
    original_import=builtins.__import__
    def imports(name,*rest,**kwargs):
        if name=='surface'or name.startswith('surface.'):return deny('source_import')()
        return original_import(name,*rest,**kwargs)
    def audit(event,values):
        if not active:return
        if event in('subprocess.Popen','os.system','os.fork','os.posix_spawn')or event.startswith('os.exec'):deny('process')()
        if event.startswith('socket.'):deny('network')()
        if event=='open'and type(values[2])is int and values[2]&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND):deny('writes')()
        if event in('os.mkdir','os.chmod','os.rename','os.remove','os.rmdir','os.link','os.symlink'):deny('writes')()
    def refuses(label,function,reason):
        try:function()
        except ValueError as error:require(reason in str(error),'wrong reason '+label+': '+str(error))
        else:raise ValueError('accepted '+label)
        checks.append(label)
    sys.addaudithook(audit)
    with ExitStack()as stack:
        active=True;stack.enter_context(patch.object(subprocess,'Popen',deny('process')))
        stack.enter_context(patch.object(base64,'b64encode',deny('encoder')))
        stack.enter_context(patch.object(signal,'signal',deny('signal')))
        stack.enter_context(patch.object(builtins,'__import__',imports))
        # Only AST-selected definitions/constants execute; all imported objects
        # are the already-loaded standard library. No controller/receiver load.
        scope=dict(__file__=str(source),Path=Path,deepcopy=deepcopy,hashlib=hashlib,json=json,os=os,signal=signal,stat=stat,
                   subprocess=subprocess,sys=sys,types=types)
        exec(compile(selected_ast(raw),str(source),'exec',dont_inherit=True),scope)
        installations={c:dict(directory='/tmp/vive-origin-late-encodings-20261108-01/'+c+'/installation')for c in CONTROLS}
        actors=[scope['fixed_actor'](i,installations)for i in range(16)]
        for actor,expected in zip(actors,manual):
            for key in('index','id','pair','control','kind','mode','root','request','request_path','cwd','environment'):
                require(actor[key]==expected[key],'manual actor association '+key)
            argv=deepcopy(expected['argv'])
            if actor['kind']=='fault':
                slots=[4+actor['mode'],5+actor['mode'],6+actor['mode']]
                require(slots==expected['unbound_argv_indices'],'independent slot indexes')
                for slot,name in zip(slots,('captured_loader.py','profile.json','bundle.json')):argv[slot]=installations[actor['control']]['directory']+'/'+name
            require(actor['argv']==argv,'independent complete argv')
            encoded=scope['request_bytes'](actor['request'])
            require(len(encoded)==expected['request_bytes']and blob(encoded)==expected['request_blob'],'manual request bytes')
            checks.append('actor/'+actor['id'])
        require(len({a['root']for a in actors})==8 and all(actors[i]['pair']==actors[i+1]['pair']and actors[i]['kind']=='healthy'and actors[i+1]['kind']=='fault'for i in range(0,16,2)),'eight immediate pairs')
        for mode in(0,1):require(sum(a['mode']==mode for a in actors)==8 and sum(a['mode']==mode and a['kind']=='healthy'for a in actors)==4,'per-mode actor count')
        checks.append('16-workers-8-roots-8-healthy-8-fault-32-predicted-attempts')
        for value in(-1,16,True,1.0):refuses('index/'+repr(value),lambda v=value:scope['fixed_actor'](v,installations),'sixteen-worker bound')
        resets=[]
        old_sys,old_signal=scope['sys'],scope['signal']
        scope['sys']=types.SimpleNamespace(platform='linux',implementation=types.SimpleNamespace(name='cpython'),version_info=(3,12,7))
        scope['signal']=types.SimpleNamespace(SIGCHLD=17,SIG_DFL=0,signal=lambda *args:resets.append(args))
        scope['initialize_sigchld']();require(resets==[(17,0)],'standalone reset before processes')
        checks.append('fake-standalone-SIGCHLD-reset')
        scope['sys'].version_info=(3,12,8)
        refuses('unreviewed-Python-branch',scope['initialize_sigchld'],'reviewed Linux CPython3.12.7')
        require(resets==[(17,0)],'wrong branch performed reset')
        scope['sys'],scope['signal']=old_sys,old_signal
        before_effects=dict(observed)
        saved_selection=scope['ROOT_SELECTION'];scope['ROOT_SELECTION']=None
        refuses('default-approval-early',lambda:scope['Controller'](types.SimpleNamespace()),'Root execution selection pending')
        scope['ROOT_SELECTION']=saved_selection
        require(observed==before_effects,'pending selection attempted effects')
        for actor in actors[1::2]:
            before=synthetic_case(actor);after=selected_transition(actor,before)
            scope['poststate'](before,after,actor);checks.append('selected-post/'+actor['id'])
            healthy=dict(actor,kind='healthy')
            if actor['control']in('N06-source-bytes','N07-import-retarget'):
                refuses('healthy-cannot-change/'+actor['id'],lambda:scope['poststate'](before,after,healthy),'unselected case')
            damaged=deepcopy(after);damaged[str(Path(actor['root'])/'requests/healthy.json')]['identity'][4]+=1
            refuses('unselected-ctime/'+actor['id'],lambda:scope['poststate'](before,damaged,actor),'unselected case')
            damaged=deepcopy(after);damaged[str(Path(actor['root'])/'unexpected')]=dict(kind='file')
            refuses('extra-node/'+actor['id'],lambda:scope['poststate'](before,damaged,actor),'case node set')
        actor=actors[1];before=synthetic_case(actor);after=selected_transition(actor,before);source_key=str(Path(actor['root'])/'pair/source.vive')
        for label,change,reason in(
            ('wrong-LF',lambda x:x[source_key].update(blob='0'*40),'N06 exact appended'),
            ('extra-append',lambda x:x[source_key].update(bytes=775),'N06 exact appended'),
            ('replacement-inode',lambda x:x[source_key]['identity'].__setitem__(1,999),'N06 device/inode/mode'),
            ('changed-mode',lambda x:x[source_key]['identity'].__setitem__(5,stat.S_IFREG|0o644),'N06 device/inode/mode')):
            damaged=deepcopy(after);change(damaged);refuses(label,lambda:scope['poststate'](before,damaged,actor),reason)
        refuses('repeat-N06',lambda:scope['poststate'](after,after,actor),'N06 original source')
        actor=actors[5];before=synthetic_case(actor);after=selected_transition(actor,before);root=Path(actor['root']);alias=str(root/'providers/selected.vive');directory=str(root/'providers')
        for label,change,reason in(
            ('same-alias-inode',lambda x:x[alias]['identity'].__setitem__(1,30),'N07 distinct'),
            ('foreign-device',lambda x:x[alias]['identity'].__setitem__(0,99),'N07 distinct'),
            ('wrong-canonical',lambda x:x[alias].update(canonical='/foreign/B.vive'),'N07 final alias'),
            ('directory-replaced',lambda x:x[directory]['identity'].__setitem__(1,99),'N07 provider directory'),
            ('directory-mode',lambda x:x[directory]['identity'].__setitem__(5,stat.S_IFDIR|0o755),'N07 provider directory'),
            ('temp-name',lambda x:x[directory]['names'].append('.selected-next.vive'),'N07 final provider names'),
            ('referent-changed',lambda x:x[str(root/'providers/B.vive')]['identity'].__setitem__(4,999),'unselected case')):
            damaged=deepcopy(after);change(damaged);refuses(label,lambda:scope['poststate'](before,damaged,actor),reason)
        # No OS or Git is used: a closed fake drives the actual guard body.
        controller=object.__new__(scope['Controller']);controller.head='1'*40;controller.protected={};controller.external={};controller.installation_before={};controller.report=dict(guards=[]);controller.save=lambda:None
        calls=[]
        def clean_git(*args):
            calls.append(args)
            if args==('rev-parse','HEAD'):return b'1'*40+b'\n'
            require(args==('status','--porcelain','--untracked-files=all'),'conservative all-files status required');return b''
        controller.git=clean_git;controller.guard('clean');checks.append('clean-full-status-positive')
        def dirty_index(*args):return b'MM control.txt\n'if args[0]=='status'else clean_git(*args)
        controller.git=dirty_index
        refuses('clean-WT-dirty-index',lambda:controller.guard('dirty-index'),'tracked source/index/untracked')
        require(('status','--porcelain','--untracked-files=all')in calls,'full porcelain omitted')
        require(not any(isinstance(n,ast.Assert)for n in ast.walk(ast.parse(raw))),'assert-only admission')
        active=False
    require(not any(observed.values()),'forbidden operation attempted')
    require(not any(n=='surface'or n.startswith('surface.')for n in sys.modules),'Surface namespace imported')
    report=dict(status='pure-late-controller-pass',optimization=sys.flags.optimize,controls=checks,guards=observed,
        source_blob=blob(raw),workers=0,queries=0,actual_Git_processes=0,limits='Definition extraction and fake data only; no receiver/helper/recipe imports, Source, installation encoding/staging, OS signals or target execution.')
    with args.output.open('x')as f:json.dump(report,f,indent=2);f.write('\n')
    print('PASS: '+str(len(checks))+' finite controller source/data controls; guards zero')


if __name__=='__main__':main()
