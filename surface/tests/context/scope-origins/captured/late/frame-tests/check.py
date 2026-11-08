# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent late-frame controls. UNRUN; Root receiver selection is unbound."""
import argparse
import ast
import base64
import builtins
from contextlib import contextmanager
from copy import deepcopy
import copy
import hashlib
import json
import os
from pathlib import Path
import sys
import types
from unittest.mock import patch

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT_RECEIVER_SELECTION={'git':'210abbe0369c85bc5d4db0446754f797e4a934df',
    'path':'surface/tests/context/scope-origins/captured/late/receiver.py',
    'bytes':7472,'blob':'f422ac7dbf6c9a94d6e526332d0c8dd1eb7dae08','error_class':'ReceiverError'}
INPUTS={'MANUAL.json':(202717,'afa69656816b08daf118092baba2b7cae933926d'),
        'MATRIX.json':(22193,'5e8a2ec9c6fc89117cebc5669f977bca1f2f817c')}
CAP=16384
effects=dict(process=0,network=0,Source_import=0,foreign_execution=0,encoder=0,writes=0)
guard_active=False
receiver_path=None


def need(value,cause):
    if not value:raise ValueError(cause)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def canonical(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode()+b'\n'


def same(a,b,cause):
    pending=[(a,b)]
    while pending:
        left,right=pending.pop();need(type(left) is type(right),cause+' type')
        if type(right) is dict:
            need(set(left)==set(right),cause+' keys');pending.extend((left[k],right[k])for k in right)
        elif type(right)is list:
            need(len(left)==len(right),cause+' length');pending.extend(zip(left,right))
        else:need(left==right,cause+' value')


def data(name):
    raw=(HERE/name).read_bytes();need((len(raw),blob(raw))==INPUTS[name],'fixed independent data '+name)
    return json.loads(raw)


def edit(value,path,replacement=None,operation='set'):
    parts=path.strip('/').split('/');parent=value
    for key in parts[:-1]:parent=parent[int(key)] if type(parent)is list else parent[key]
    key=int(parts[-1]) if type(parent)is list else parts[-1]
    if operation=='add':
        need(type(parent)is dict and key not in parent,'new mutation path');parent[key]=deepcopy(replacement)
    else:
        old=parent[key]
        if operation=='delete':del parent[key]
        else:
            need(canonical(old)!=canonical(replacement),'nonvacuous mutation');parent[key]=deepcopy(replacement)


def changed(case,rows,wires):
    row=rows[case['base']];actor=row['id'];request=deepcopy(row['request']);reply=deepcopy(row['reply'])
    rc=0;stderr=b'';stdout=wires[row['index']];scope=case['scope'];op=case['operation']
    if scope in ('reply','request'):
        target=reply if scope=='reply' else request
        for item in case.get('changes',[case]):edit(target,item['path'],item.get('value'),item.get('operation','set'))
        stdout=canonical(reply)
    elif scope=='actor':actor=rows[case['value']]['id']
    elif scope=='transport':
        if op=='stdout-text':stdout=stdout.decode()
        elif op=='stdout-bytearray':stdout=bytearray(stdout)
        elif op=='stdout-none':stdout=None
        elif op=='stderr-text':stderr=''
        elif op=='stderr-nonempty':stderr=b'error\n'
        elif op=='rc-boolean':rc=False
        elif op=='rc-float':rc=0.0
        elif op=='rc-65':rc=65
        elif op=='no-final-LF':stdout=stdout[:-1]
        elif op=='double-LF':stdout+=b'\n'
        elif op=='leading-LF':stdout=b'\n'+stdout
        elif op=='truncated':stdout=stdout[:-7]+b'\n'
        elif op=='concatenated':stdout+=stdout
        elif op=='empty':stdout=b''
        elif op=='null-JSON':stdout=b'null\n'
        elif op=='duplicate-key':stdout=b'{"status":"ok",'+stdout[1:]
        elif op in ('float-JSON','NaN-JSON','Infinity-JSON'):
            token={'float-JSON':b'43.0','NaN-JSON':b'NaN','Infinity-JSON':b'Infinity'}[op]
            need(stdout.count(b'"configured_members":43')==1,'unique literal transport mutation')
            stdout=stdout.replace(b'"configured_members":43',b'"configured_members":'+token)
        elif op=='invalid-UTF8':stdout=b'\xff\n'
        elif op=='NUL-tail':stdout=stdout[:-1]+b'\0\n'
        elif op in ('over-cap','over-cap-invalid-UTF8'):
            stdout=stdout[:-1]+b' '*(CAP-len(stdout)+1)+b'\n'
            if op.endswith('invalid-UTF8'):stdout=b'\xff'+stdout[1:]
        else:raise ValueError('unknown frozen transport operation')
    else:raise ValueError('unknown frozen mutation scope')
    return actor,dict(sent_request=request,returncode=rc,stdout=stdout,stderr=stderr)


@contextmanager
def observe_decode(raw):
    old=sys.getprofile();counts=dict(bytes_decode=0,json_decode=0,facts_deepcopy=0)
    codes={json.loads.__code__,json.JSONDecoder.decode.__code__,json.JSONDecoder.raw_decode.__code__}
    def observe(frame,event,arg):
        if event=='call':
            if frame.f_code in codes:counts['json_decode']+=1
            if frame.f_code is copy.deepcopy.__code__:
                value=frame.f_locals.get('x')
                if type(value)is dict and value.get('status')=='collected-internal' and 'site'in value and 'trap_duty'in value:
                    counts['facts_deepcopy']+=1
        elif event=='c_call' and getattr(arg,'__name__',None)=='decode' and getattr(arg,'__self__',None)is raw:
            counts['bytes_decode']+=1
    sys.setprofile(observe)
    try:yield counts
    finally:sys.setprofile(old)


def main():
    global guard_active,receiver_path
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--root',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    need(ROOT_RECEIVER_SELECTION is not None,'Root receiver source/refusal-class selection is unbound; no tests authorized')
    selection=ROOT_RECEIVER_SELECTION
    need(set(selection)=={'git','path','bytes','blob','error_class'},'closed external receiver selection')
    need(a.root.resolve(strict=True)==a.root.absolute(),'canonical Root fixture path')
    need(a.output.is_absolute()and not os.path.lexists(a.output),'fresh absolute report')
    manual=data('MANUAL.json');matrix=data('MATRIX.json');rows=manual['rows'];wires={}
    need(len(rows)==16 and len(matrix['additive_refusals'])==81,'frozen independent case counts')
    for row in rows:
        raw=(HERE/row['wire']).read_bytes()
        need(raw==canonical(row['reply'])and(len(raw),blob(raw))==(row['wire_bytes'],row['wire_blob']),'literal manual wire')
        wires[row['index']]=raw
    for name,record in manual['source_objects'].items():
        raw=(a.root/name).read_bytes();need((len(raw),blob(raw))==(record['bytes'],record['blob']),'fixed primary source '+name)
    receiver_path=a.root/selection['path'];need(receiver_path.resolve(strict=True)==receiver_path and receiver_path.is_file(),'selected receiver path')
    raw=receiver_path.read_bytes();need((len(raw),blob(raw))==(selection['bytes'],selection['blob']),'fixed Root receiver source')
    report=dict(status='running',optimization=sys.flags.optimize,receiver_selection=selection,
        primary_git=manual['primary_git'],original_healthy=8,original_fault=8,original_frames=0,
        cap_positives=0,additive_refusals=[],unknown_API_refusals=[],copies=dict(request=0,reply=0,healthy_fact=0),
        API_calls=dict(expected_request=0,expected_reply=0,receive=0),ordering=[],first_failure=None)
    def deny_encoder(*unused,**kw):effects['encoder']+=1;raise RuntimeError('no source encoder')
    try:
        guard_active=True
        with patch.object(base64,'b64encode',deny_encoder):
            module=types.ModuleType('_Root_selected_late_frame_receiver');module.__file__=str(receiver_path)
            sys.modules[module.__name__]=module
            exec(compile(raw,str(receiver_path),'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__)
            error=getattr(module,selection['error_class']);need(isinstance(error,type)and issubclass(error,ValueError),'controlled refusal class')
            receiver=module.Receiver(a.root)
            def call(name,*args,**kw):report['API_calls'][name]+=1;return getattr(receiver,name)(*args,**kw)
            def positive(row,wire=None):
                request=deepcopy(row['request']);before=deepcopy(request)
                result=call('receive',row['id'],sent_request=request,returncode=0,stdout=wires[row['index']]if wire is None else wire,stderr=b'')
                same(request,before,'sent request unmodified');same(result,row['expected_facts'],'full manual facts or fault None');return result
            def refuse(name,*args,method='receive',**kw):
                try:call(method,*args,**kw)
                except error:return
                raise ValueError('accepted frozen refusal '+name)
            for row in rows:
                request=call('expected_request',row['id']);same(request,row['request'],'manual expected request')
                edit(request,'/selection/function',999)
                same(call('expected_request',row['id']),row['request'],'fresh request copy');report['copies']['request']+=1
                reply=call('expected_reply',row['id']);same(reply,row['reply'],'full manual expected reply')
                edit(reply,'/status','changed-copy')
                same(call('expected_reply',row['id']),row['reply'],'fresh reply copy');report['copies']['reply']+=1
                result=positive(row);report['original_frames']+=1
                if row['kind']=='healthy':
                    edit(result,'/domains/Byte/1',62);positive(row);report['copies']['healthy_fact']+=1
                padded=wires[row['index']][:-1]+b' '*(CAP-len(wires[row['index']]))+b'\n'
                need(len(padded)==CAP,'exact cap');positive(row,padded);report['cap_positives']+=1
            for case in matrix['additive_refusals']:
                positive(rows[case['base']]);actor,arguments=changed(case,rows,wires)
                refuse(case['id'],actor,**arguments);report['additive_refusals'].append(case['id'])
            for value in matrix['unknown_actor_values']:
                for method in ('expected_request','expected_reply','receive'):
                    kw=dict(sent_request=deepcopy(rows[0]['request']),returncode=0,stdout=wires[0],stderr=b'')if method=='receive'else{}
                    refuse(repr(value),value,method=method,**kw);report['unknown_API_refusals'].append(dict(value=value,method=method))
            with observe_decode(wires[0])as seen:positive(rows[0])
            need(all(seen[key]>0 for key in ('bytes_decode','json_decode','facts_deepcopy')),
                 'nonvacuous standard decoder and fact-copy observation');report['ordering'].append(dict(kind='in-bounds-anchor',**seen))
            for kind in ('over-cap','over-cap-invalid-UTF8'):
                actor,kw=changed(dict(base=0,scope='transport',operation=kind),rows,wires)
                with observe_decode(kw['stdout'])as seen:refuse(kind,actor,**kw)
                same(seen,dict(bytes_decode=0,json_decode=0,facts_deepcopy=0),'cap before decode/focus')
                report['ordering'].append(dict(kind=kind,**seen))
        need(not any(effects.values()),'guarded effects zero')
        same(report['API_calls'],dict(expected_request=38,expected_reply=38,receive=211),'finite API call counts')
        report['status']='passed-independent-late-frame-data-controls'
    except BaseException as error:
        report.update(status='failed',first_failure=dict(type=type(error).__name__,message=str(error)))
        raise
    finally:
        guard_active=False;report['guards']=effects.copy()
        with a.output.open('x')as stream:json.dump(report,stream,indent=2);stream.write('\n')
    print('PASS:16 original frames;81 additive refusals;18 unknown API refusals;16 cap positives; fresh copies and cap ordering')


if __name__=='__main__':
    def audit(event,args):
        if not guard_active:return
        kind=None
        if event in ('subprocess.Popen','os.system','os.posix_spawn','os.exec','os.fork'):kind='process'
        elif event.startswith('socket.'):kind='network'
        elif event=='import'and(args[0]=='surface'or args[0].startswith('surface.')):kind='Source_import'
        elif event=='exec':
            name=args[0].co_filename
            if ('/surface/'in name or name.startswith('vive-captured://'))and name!=str(receiver_path):kind='foreign_execution'
        elif event=='open'and type(args[2])is int and args[2]&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND):kind='writes'
        elif event in ('os.mkdir','os.rename','os.remove','os.rmdir','os.link','os.symlink','os.chmod'):kind='writes'
        if kind:effects[kind]+=1;raise RuntimeError('forbidden receiver-test effect '+kind)
    sys.addaudithook(audit)
    main()
