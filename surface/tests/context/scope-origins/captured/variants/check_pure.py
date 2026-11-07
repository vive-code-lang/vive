# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Pure fixed-slot and fake-actor controls; never stage or run a target."""
import argparse
import base64
import builtins
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
from types import SimpleNamespace
from unittest.mock import patch


def need(value, message):
    if not value:raise ValueError(message)


def actual_schema_controls(module, root, positives, checks, refuse):
    target=Path('/selected/python3.12')
    stamp=SimpleNamespace(st_dev=1,st_ino=2,st_size=3,st_mtime_ns=4,st_ctime_ns=5,st_mode=0o120777)
    with patch.object(Path,'resolve',return_value=target),patch.object(Path,'lstat',return_value=stamp):
        alias=module.running_python_association('/different/logical/python',target)
        need(alias['logical']=='/different/logical/python' and alias['canonical']==str(target),'same-image alias policy')
    checks.append('controller-different-logical-alias-same-selected-image')
    with patch.object(Path,'resolve',return_value=Path('/foreign/python')):
        refuse('controller-alias-foreign-image',lambda:module.running_python_association('/different/logical/python',target),'controller Python image differs')
    changed=SimpleNamespace(**vars(stamp));changed.st_ino=99
    with patch.object(Path,'resolve',return_value=target),patch.object(Path,'lstat',return_value=changed):
        refuse('controller-alias-link-identity-change',lambda:module.same(module.running_python_association('/different/logical/python',target),alias,'association changed'),'association changed')
    need([name for name,_ in module.source_targets(positives)]==['pair/source.vive','shadow.vive','providers/reader.vive'],'actual3 source-row mapping')
    checks.append('actual-POSITIVES-three-source-targets')
    runtime=json.loads((root/'surface/tests/context/scope-origins/captured/runtime-selection.json').read_bytes())
    for kind in ('artifact','build_record'):
        row=runtime['query'][kind];selected=dict(path=str(root/row['path']),bytes=row['bytes'],blob=row['blob'])
        need(module.query_path(root,selected,row)==root/row['path'],'actual query schema mapping')
        wrong=deepcopy(selected);wrong['blob']='0'*40
        refuse('actual-'+kind+'-wrong-object',lambda s=wrong,r=row:module.query_path(root,s,r),'query path/object association')
    packet=root/'surface/tests/context/scope-origins/captured'
    saved=root/'.research-cache/evidence/pattern-in-scope/scoped-origin-positives-20261107/positive-01/installation'
    old_bundle=(saved/'bundle.json').read_bytes()
    need(module.blob(old_bundle)=='576c1ece7151e1662e5836572f9591ae8c71752e','actual saved healthy bundle changed')
    decoded={row['module']:base64.b64decode(row['source_b64'],validate=True) for row in json.loads(old_bundle)['members']}
    bootstrap=(saved/'captured_loader.py').read_bytes()
    for name in ('healthy','N04-absolute-label','N04-omitted-trace','N08-closed-session'):
        approval_raw=(packet/('approval.json'if name=='healthy'else'variants/approvals/'+name+'.json')).read_bytes()
        approval=json.loads(approval_raw);sources=deepcopy(decoded)
        if name!='healthy':sources['surface.tools.worker']=(root/approval['members'][-1]['physical']).read_bytes()
        profile=dict(schema='vive-captured-profile/1',namespaces=approval['namespaces'],entrypoint=approval['entrypoint'],
            members=[dict(module=r['module'],path=r['logical'],package=r['package'],blob=r['blob'])for r in approval['members']])
        # Opaque data tokens, not source encoding. A closed decoder supplies only
        # the already-retained43 bodies plus the exact known variant worker.
        bundle=dict(schema='vive-captured-bundle/1',members=[dict(module=r['module'],source_b64='opaque:'+r['module'])for r in approval['members']])
        manifest=json.loads((saved/'manifest.json').read_bytes());manifest.update(installation=module.IDENTITIES[name],source_bytes=approval['source_bytes'])
        data={key:json.dumps(value).encode()for key,value in(('profile.json',profile),('bundle.json',bundle),('manifest.json',manifest))}
        data.update({'approval.json':approval_raw,'captured_loader.py':bootstrap})
        offered=dict(directory=str(saved),files={key:dict(bytes=len(raw),blob=module.blob(raw))for key,raw in data.items()})
        calls=[]
        def approved(*args):
            need(args==((root,)if name=='healthy'else(root,name)),'recipe approved argument shape')
            calls.append('approved');return approval,profile,approval_raw
        def verify(*args):
            need(args[:-1]==((root,)if name=='healthy'else(root,name)),'recipe verify argument shape')
            module.same(args[-1],profile,'complete offered profile');calls.append('verify')
        controller=module.Controller.__new__(module.Controller);controller.root=root;controller.installations={}
        def protect(path,expected):
            raw=data[path.name];module.exact(dict(bytes=len(raw),blob=module.blob(raw)),expected);return raw
        controller.protect=protect
        def decode(token,validate):
            need(validate is True and token.startswith('opaque:'),'closed decoder input')
            return sources[token[len('opaque:'):]]
        with patch.object(module.base64,'b64decode',decode):
            controller.verify_installation(name,offered,SimpleNamespace(approved=approved,verify_offered_profile=verify))
        need(calls==['approved','verify'],'recipe external approval/complete comparison closure')
        checks.append('actual-schema43-'+name+'-recipe-closure')


def main():
    parser=argparse.ArgumentParser(description=__doc__); parser.add_argument('--root',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True); args=parser.parse_args()
    source=Path(__file__).resolve().with_name('check.py')
    raw=(args.root/'surface/tests/context/scope-origins/captured/variants/POSITIVES.json').read_bytes()
    positives=json.loads(raw); manual=positives['records'][0]; request=manual['request']
    guards=dict(process=0,encoder=0,language=0,helper=0,signal=0,writes=0,network=0); checks=[]; active=False
    def deny(key):
        def denied(*unused,**unused_kw):guards[key]+=1; raise RuntimeError('forbidden pure operation: '+key)
        return denied
    real_import=builtins.__import__
    def imports(name,*rest,**kw):
        if name in ('surface','core') or name.startswith(('surface.','core.')):return deny('language')(name)
        return real_import(name,*rest,**kw)
    def audit(event,values):
        if not active:return
        if event in ('subprocess.Popen','os.system','os.posix_spawn','os.exec','os.fork'):deny('process')()
        if event in ('os.kill','os.killpg'):deny('signal')()
        if event.startswith('socket.'):deny('network')()
        if event=='open' and type(values[2])is int and values[2]&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND):deny('writes')()
        if event in ('os.mkdir','os.chmod','os.rename','os.remove','os.rmdir','os.link','os.symlink'):deny('writes')()
        if event=='exec' and values[0].co_filename!=str(source) and ('/surface/' in values[0].co_filename or '/core/' in values[0].co_filename):deny('helper')()
    sys.addaudithook(audit); state=dict(status='preparing',optimization=sys.flags.optimize,first_failure=None)
    def refuse(label,call,reason):
        try:call()
        except ValueError as error:need(reason in str(error),'wrong refusal '+label+': '+str(error))
        else:raise ValueError('accepted '+label)
        checks.append(label)
    try:
        active=True
        with patch.object(subprocess,'Popen',deny('process')),patch.object(base64,'b64encode',deny('encoder')),patch.object(builtins,'__import__',imports),patch.object(signal,'signal',deny('signal')):
            spec=importlib.util.spec_from_file_location('_variant_controller_pure',source)
            module=importlib.util.module_from_spec(spec);sys.modules[spec.name]=module;spec.loader.exec_module(module)
            need(module.blob(raw)=='7be2a6df33581d7c2fd7f9133f7df1064dbf75b4','fixed manual fixture changed')
            actual_schema_controls(module,args.root,positives,checks,refuse)
            with patch.object(module,'ROOT_SELECTION',None):
                refuse('absent-selection-before-initialization',lambda:module.Controller(SimpleNamespace()),'selection pending')
            controller=module.Controller.__new__(module.Controller)
            controller.root=Path('/pure-root');controller.out=Path('/pure-output')
            controller.installations={name:dict(directory=Path('/pure-installation')/name) for name in ('healthy','N04-absolute-label','N04-omitted-trace','N08-closed-session')}
            manual_actors=[]
            for mode in (0,1):
                for variant,anchor in (('N04-absolute-label','before/worker/2'),('N04-omitted-trace','shadow/run/5'),('N08-closed-session','before/worker/2')):
                    for kind in ('healthy','fault'):
                        index=len(manual_actors);installed=Path('/pure-installation')/('healthy' if kind=='healthy' else variant)
                        actor=dict(index=index,mode=mode,variant=variant,anchor=anchor,kind=kind,
                            argv=['/usr/sbin/python3','-I','-S','-B',*(['-O']if mode else[]),str(installed/'captured_loader.py'),str(installed/'profile.json'),str(installed/'bundle.json'),'/pure-output/workers/'+str(index).zfill(2)+'/request.json'],
                            cwd='/pure-root',environment={'PATH':'/usr/sbin:/usr/bin:/bin','LC_ALL':'C.UTF-8','TZ':'UTC'},timeout=600)
                        module.same(controller.expected_actor(index),actor,'independent literal argv');manual_actors.append(actor)
            checks.append('12independent-argv6pairs2modes-no-calibration')
            for value in (-1,12,True,1.0):refuse('invalid-slot-'+str(value),lambda v=value:module.fixed_slot(v),'twelve-worker bound')
            wire=module.request_bytes({'integer':11,'float':11.0,'Boolean':True})
            need(b'11.0' in wire and b'true' in wire,'request scalar types normalized');checks.append('float-and-Boolean-request-preservation')
            controller.plan=deepcopy(manual_actors)
            controller.receiver=SimpleNamespace(expected_request=lambda variant:deepcopy(request))
            controller.report=dict(actors=[],first_failure=None,failures=[],status='pure',workers_completed=0,workers_validated=0,healthy=0,fault=0,
                reported_checked_queries=0,predicted_child_attempts=0,predicted_snapshot_invocations=0,modes={str(m):dict(completed=0,validated=0,healthy=0,fault=0,reported_queries=0)for m in(0,1)})
            controller.save=lambda:None;staged=[];controller.own=lambda path,data:staged.append((str(path),data));controller.guard=lambda *a,**k:None
            controller.process=SimpleNamespace(run_process=deny('process'))
            for label,change in (('mutated-plan-argv',lambda a:a['argv'].append('--trace')),('mode-Boolean',lambda a:a.update(mode=False)),('extra-actor',lambda a:a.update(extra=True))):
                bad=deepcopy(controller.plan[0]);change(bad)
                refuse(label,lambda a=bad:controller.invoke(0,a,request),'independent exact argv/order')
            sent=deepcopy(request);sent['profile']='other'
            refuse('request-cannot-select-profile',lambda:controller.invoke(0,deepcopy(manual_actors[0]),sent),'independent request association')
            previous=deepcopy(manual_actors[0]);previous.update(validated=False,outcome='completed');controller.report['actors']=[previous]
            refuse('unvalidated-healthy-blocks-fault',lambda:controller.invoke(1,deepcopy(manual_actors[1]),request),'healthy must immediately')
            previous['validated']=True;previous['argv'][-1]='foreign'
            refuse('wrong-immediate-healthy-argv',lambda:controller.invoke(1,deepcopy(manual_actors[1]),request),'predecessor identity')
            need(not staged,'failed plan staged data')
            controller.report['actors']=[]
            healthy=deepcopy(manual['expected_by_mode']['0']['expected_outer'])
            def fake_receive(variant,mode,kind,**kw):
                need(kw['sent_request']==request and kw['returncode']==0 and kw['stderr']==b'','fake reader envelope')
                return json.loads(kw['stdout'])
            controller.receiver.receive=fake_receive
            controller.process=SimpleNamespace(run_process=lambda *a,**k:SimpleNamespace(returncode=0,stdout=module.request_bytes(healthy),stderr=b''))
            controller.invoke(0,deepcopy(manual_actors[0]),request)
            fault=dict(status='ok',result=dict(status='unavailable',reason='source-mismatch',core_admission='not-run'))
            controller.process=SimpleNamespace(run_process=lambda *a,**k:SimpleNamespace(returncode=0,stdout=module.request_bytes(fault),stderr=b''))
            controller.invoke(1,deepcopy(manual_actors[1]),request)
            need([controller.report[k]for k in('workers_completed','workers_validated','healthy','fault','reported_checked_queries','predicted_child_attempts','predicted_snapshot_invocations')]==[2,2,1,1,2,3,3],'partial fake counters')
            checks.append('two-fake-actors-only-predictions-vs-reported-counts')
            class TimeoutInput:
                def run_process(self,*unused,**kw):raise subprocess.TimeoutExpired('manual-fake',1,output=b'partial-out',stderr=b'partial-error')
            controller.process=TimeoutInput();controller.receiver.expected_request=lambda variant:deepcopy(request)
            try:controller.invoke(2,deepcopy(manual_actors[2]),request)
            except subprocess.TimeoutExpired:pass
            else:raise ValueError('fake timeout swallowed')
            need(controller.report['first_failure']['type']=='TimeoutExpired' and any(data==b'partial-out'for _,data in staged),'first failure/raw stream lost')
            controller.failure('secondary',ValueError('manual final guard'))
            need(controller.report['first_failure']['type']=='TimeoutExpired','secondary replaced first failure');checks.append('fake-timeout-streams-first-cause-preserved')
            need(not any(guards.values()),'forbidden operation attempted')
            state.update(status='passed-pure-variant-controller',controls=len(checks),checks=checks,guards=guards,actual_targets_encoding_staging_Git_signals=0,
                fake_calls=3,full_campaign_synthesized=False,source_blob=module.blob(source.read_bytes()),limits='Pure argv/data/fake actors only; fake reader is not a runtime/whole-W qualification, and no installation or helper was imported.')
    except BaseException as error:
        state.update(status='failed-pure-variant-controller',first_failure=dict(type=type(error).__name__,message=str(error)),guards=guards);raise
    finally:
        active=False;args.output.write_text(json.dumps(state,indent=2)+'\n')
    print('PASS: '+str(len(checks))+' pure controller controls; all guards zero')


if __name__=='__main__':main()
