# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent parser95df metadata controls; fixed reviewed recipe source."""
import argparse
import base64
import builtins
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import types

sys.dont_write_bytecode = True
ROOT_RECIPE_SELECTION = {'git': 'd9c1a46e9b68db5e95041372b8dfdcc1c66479d1', 'path': 'surface/tests/context/scope-origins/captured/parser95df/installation.py', 'bytes': 9699, 'blob': 'ddd38fd6d02273bb7c0900d947235f6a18b85279'}
DATA = 'surface/tests/context/scope-origins/captured/parser95df/recipe-controls/'
MANIFEST = (3813, '360f59ac6fc2f1f4a01b8cce376a96bd3142f0f7')
APPROVAL = dict(git='3137b7300f52f69458f502fbaa36168aa303bb16',
    path='surface/tests/context/scope-origins/captured/parser95df/approval.json',
    bytes=15882, blob='b986224d996956bfdb54d78f4b0e4f695f54675c')


class GuardError(RuntimeError):
    pass


def need(value, reason):
    if not value:
        raise RuntimeError(reason)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def same(actual, expected, reason):
    need(type(actual) is type(expected), reason+' (type)')
    if isinstance(expected, dict):
        need(actual.keys()==expected.keys(), reason+' (keys)')
        for key in expected: same(actual[key],expected[key],reason+'/'+str(key))
    elif isinstance(expected, (list,tuple)):
        need(len(actual)==len(expected),reason+' (length)')
        for i,(a,b) in enumerate(zip(actual,expected)):same(a,b,reason+'/'+str(i))
    else:
        need(actual==expected, reason)


def identity(info):
    return [info.st_dev,info.st_ino,info.st_size,info.st_mtime_ns,info.st_ctime_ns,info.st_mode]


def read(path, expected=None):
    need(path.is_absolute() and path==path.resolve(strict=True),'canonical selected file')
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW),'rb') as f:
        before=os.fstat(f.fileno());need(stat.S_ISREG(before.st_mode),'regular selected file')
        raw=f.read();need(identity(before)==identity(os.fstat(f.fileno()))==identity(path.lstat()),'selected file changed')
    if expected:need((len(raw),blob(raw))==expected,'selected byte object differs')
    return raw


def selected():
    row=ROOT_RECIPE_SELECTION
    need(type(row) is dict and set(row)=={'git','path','bytes','blob'},'Root recipe selection pending')
    need(all(type(row[k]) is str for k in ('git','path','blob'))
         and len(row['git'])==len(row['blob'])==40
         and set(row['git']+row['blob'])<=set('0123456789abcdef')
         and type(row['bytes']) is int and row['bytes']>0,'closed Root source selection')
    need(row['path'].startswith('surface/tests/context/scope-origins/captured/parser95df/')
         and '..' not in Path(row['path']).parts and not Path(row['path']).is_absolute(),'closed recipe path')
    return dict(row)


def data(root):
    raw=read(root/DATA/'MANIFEST.json',MANIFEST); manifest=json.loads(raw); result={}
    for row in manifest['files']:
        path=Path(row['path']);need(not path.is_absolute() and '..' not in path.parts and row['path'] not in result,'safe unique data member')
        payload=read(root/DATA/path,(row['bytes'],row['blob']))
        need(hashlib.sha256(payload).hexdigest()==row['sha256'],'selected data SHA256')
        result[row['path']]=payload
    return result


def pointer(value, path):
    parts=[p.replace('~1','/').replace('~0','~') for p in path.split('/')[1:]]
    for part in parts:
        value=value[int(part)] if type(value) is list else value[part]
    return value


def changes(value, operations):
    value=deepcopy(value)
    for change in operations:
        op=change['op'];path=change.get('path','')
        if path=='':
            need(op=='set','unsupported root mutation');value=deepcopy(change['value']);continue
        parent_path,_,key=path.rpartition('/');parent=pointer(value,parent_path)
        key=int(key) if type(parent) is list else key
        if op=='set':parent[key]=deepcopy(change['value'])
        elif op=='remove':del parent[key]
        elif op=='copy':parent[key]=deepcopy(pointer(value,change['from']))
        elif op=='append-copy':pointer(value,path).append(deepcopy(pointer(value,change['from'])))
        elif op=='append':pointer(value,path).append(deepcopy(change['value']))
        elif op=='swap':
            # Swap has paths, not path; handled before parent resolution below.
            raise RuntimeError('swap must use its two-pointer path')
        else:raise RuntimeError('unknown frozen JSON operation '+op)
    return value


def mutate_json(value, operations):
    for operation in operations:
        if operation['op']=='swap':
            value=deepcopy(value);left,right=operation['paths']
            lp,_,lk=left.rpartition('/');rp,_,rk=right.rpartition('/')
            a,b=pointer(value,lp),pointer(value,rp)
            lk=int(lk) if type(a) is list else lk;rk=int(rk) if type(b) is list else rk
            a[lk],b[rk]=deepcopy(b[rk]),deepcopy(a[lk])
        else:value=changes(value,[operation])
    return value


def mutate_return_in_place(value, operations):
    # Deliberately retain the actual nested references returned by the recipe.
    # Replacing a copied root would miss a fresh-root/shared-child defect.
    for op in operations:
        if op['op']=='append':pointer(value,op['path']).append(deepcopy(op['value']))
        else:
            need(op['op']=='set','known returned-object mutation')
            parent_path,_,key=op['path'].rpartition('/');parent=pointer(value,parent_path)
            parent[int(key) if type(parent) is list else key]=deepcopy(op['value'])


def external_case(case, fixtures, original):
    raw=original
    for op in case['changes']:
        kind=op['op']
        if kind=='raw-fixture':raw=fixtures[op['path']]
        elif kind=='serialize-compact-sorted-no-LF':raw=json.dumps(json.loads(raw),sort_keys=True,separators=(',',':')).encode()
        elif kind=='append-raw':raw+=bytes.fromhex(op['hex'])
        elif kind=='replace-raw-byte':raw=raw[:op['offset']]+bytes.fromhex(op['hex'])+raw[op['offset']+1:]
        elif kind=='response-type':raw=raw.decode('utf-8') if op['type']=='str' else bytearray(raw)
        elif kind=='set':raw=(json.dumps(mutate_json(json.loads(raw),[op]),indent=2,allow_nan=False)+'\n').encode()
        else:raise RuntimeError('unknown frozen external operation '+kind)
    return raw


def header(obj):
    return (obj['oid']+' '+obj['type']+' '+str(obj['bytes'])+'\n').encode('ascii')


def parts(raw, objects, payload):
    frames=[];offset=0
    for obj in objects:
        h=header(obj);need(raw[offset:offset+len(h)]==h,'independent fixture header')
        offset+=len(h);body=b''
        if payload:
            body=raw[offset:offset+obj['bytes']];offset+=obj['bytes']
            need(len(body)==obj['bytes'] and raw[offset:offset+1]==b'\n','independent fixture payload')
            offset+=1
        frames.append([h,body,b'\n' if payload else b''])
    need(offset==len(raw),'independent fixture tail')
    return frames


def mutate_batch(case, fixtures, objects):
    mode=case['mode'];raw=fixtures[case['base']];op=case['change'];kind=op['op']
    if kind=='raw-fixture':return fixtures[op['path']]
    if kind=='response-type':return raw.decode('utf-8') if op['type']=='str' else bytearray(raw)
    if kind in ('append','prepend'):
        extra=bytes.fromhex(op['hex']);return raw+extra if kind=='append' else extra+raw
    payload=mode=='payload';frames=parts(raw,objects,payload)
    if kind in ('replace-header','header-field','header-extra','header-newline'):
        i=op['index'];h=frames[i][0]
        if kind=='replace-header':h=op['header'].encode()
        elif kind=='header-field':
            fields=h[:-1].decode().split(' ');fields[{'oid':0,'type':1,'size':2}[op['field']]]=op['value'];h=(' '.join(fields)+'\n').encode()
        elif kind=='header-extra':h=h[:-1]+op['text'].encode()+b'\n'
        else:h=h[:-1]+bytes.fromhex(op['hex'])
        frames[i][0]=h
    elif kind=='swap-records':
        a,b=op['indices'];frames[a],frames[b]=frames[b],frames[a]
    elif kind=='replace-record-copy':frames[op['index']]=deepcopy(frames[op['from']])
    elif kind=='append-record-copy':frames.append(deepcopy(frames[op['from']]))
    elif kind=='remove-record':del frames[op['index']]
    elif kind=='xor-payload-byte':
        i=op['record'];b=bytearray(frames[i][1]);b[op['offset']]^=op['value'];frames[i][1]=bytes(b)
    elif kind in ('remove','replace','insert'):
        need(op['at']=='first-payload-terminator','known terminator mutation')
        extra=bytes.fromhex(op.get('hex',''))
        if kind=='remove':frames[0][2]=b''
        elif kind=='replace':frames[0][2]=extra
        else:frames[0][1]+=extra
    elif kind=='truncate':
        first=b''.join(frames[0]);second=frames[1]
        if op['at']=='second-header-midpoint':return first+second[0][:len(second[0])//2]
        need(op['at']=='second-payload-final-byte','known payload truncation')
        return first+second[0]+second[1][:-1]
    else:raise RuntimeError('unknown frozen batch mutation '+kind)
    return b''.join(b''.join(frame) for frame in frames)


class Effects:
    def __init__(self):
        self.active=False
        self.counts={k:0 for k in ('process','network','Source_import','encoder','capture','writes','dynamic_execution')}

    def deny(self,key):
        self.counts[key]+=1;raise GuardError('forbidden '+key)

    def audit(self,event,args):
        if not self.active:return
        if event.startswith(('subprocess.','os.exec','os.spawn')) or event in ('os.system','os.fork','os.forkpty'):self.deny('process')
        if event.startswith('socket.'):self.deny('network')
        if event=='import' and (args[0]=='surface' or args[0].startswith('surface.')):self.deny('Source_import')
        if event in ('os.mkdir','os.remove','os.rmdir','os.rename','os.symlink','os.link','os.chmod','os.utime','os.truncate'):self.deny('writes')
        if event=='open':
            mode=args[1];flags=args[2]
            if (type(mode) is str and any(c in mode for c in 'wax+')) or (type(flags) is int and flags&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND)):self.deny('writes')


class FakeGit:
    def __init__(self,root,raw,metadata,requests):
        self.root=root;self.raw=raw;self.metadata=metadata;self.requests=requests
        self.calls=[];self.result_fault=None;self.total_calls=0

    def run(self,argv,**kwargs):
        need(type(argv) is list and all(type(s) is str for s in argv),'binary Git argv shape')
        need(Path(kwargs.get('cwd',''))==self.root and kwargs.get('capture_output') is True,'selected Git cwd/capture')
        need(not kwargs.get('text',False) and kwargs.get('encoding') is None,'binary Git output only')
        need(type(kwargs.get('timeout')) in (int,float) and 0<kwargs['timeout']<=60,'bounded Git timeout')
        need(set(kwargs)<={'cwd','capture_output','timeout','check','input','text','encoding'},'unknown fake Git option')
        index=len(self.calls)%2
        expected=['/usr/bin/git','show',APPROVAL['git']+':'+APPROVAL['path']] if index==0 else ['/usr/bin/git','cat-file','--batch-check']
        if argv!=expected:raise GuardError('unselected Git argv/order')
        if index==0:need(kwargs.get('input') is None,'approval read has no offered stdin')
        else:same(kwargs.get('input'),self.requests,'complete44 addressed stdin')
        self.calls.append(dict(argv=list(argv),input_bytes=len(kwargs.get('input') or b'')))
        self.total_calls+=1
        output=self.raw if index==0 else self.metadata;rc=0;stderr=b''
        if self.result_fault is not None and index==self.result_fault[0]:
            change=self.result_fault[1];rc=change.get('returncode',0);stderr=bytes.fromhex(change.get('stderr_hex',''))
        return subprocess.CompletedProcess(argv,rc,output,stderr)


class Runner:
    def __init__(self,module,root,fixtures,effects,report):
        self.module=module;self.root=root;self.fixtures=fixtures;self.effects=effects;self.report=report
        self.original=fixtures['APPROVAL-ORIGINAL.json'];self.record=json.loads(self.original)
        self.profile=json.loads(fixtures['EXPECTED-PROFILE.json'])
        self.packet=json.loads(fixtures['CONTROLS.json']);self.batch=json.loads(fixtures['BATCH-CONTROLS.json'])
        self.copies=json.loads(fixtures['COPY-CONTROLS.json'])['controls']
        toy=json.loads(fixtures['fixtures/batch2.expected.json'])['records']
        self.toy_objects=[{k:r[k] for k in ('oid','type','bytes')} for r in toy]
        self.toy_payloads=[bytes.fromhex(r['payload_hex']) for r in toy]
        self.objects=deepcopy(self.batch['expected_objects'])
        self.git=FakeGit(root,self.original,fixtures['fixtures/batch44.check.bin'],fixtures['fixtures/batch44.requests.bin'])
        self.positive_calls=0;self.batch_positive_calls=0

    def reset(self):
        self.git.calls=[];self.git.raw=self.original;self.git.result_fault=None

    def positive(self):
        self.reset();returned=self.module.approved(self.root)
        need(type(returned) is tuple and len(returned)==3,'approved three-value tuple')
        same(returned[0],self.record,'independent complete external record')
        same(returned[1],self.profile,'independent complete profile')
        same(returned[2],self.original,'independent exact raw approval')
        need(len(self.git.calls)==2,'one approval plus one metadata read')
        self.reset();offered=deepcopy(self.profile);before=deepcopy(offered)
        same(self.module.verify_offered_profile(self.root,offered),None,'verify success result')
        same(offered,before,'positive offered input unchanged');need(len(self.git.calls)==2,'verify one metadata admission')
        self.positive_calls+=1

    def refusal(self,label,call,exact=None):
        try:call()
        except ValueError as error:
            need(type(error) is ValueError and bool(str(error)),'explicit ValueError refusal')
            if exact is not None:same(str(error),exact,'exact ordinary refusal category')
            return dict(id=label,outcome='controlled-ValueError',reason=str(error))
        except BaseException as error:raise RuntimeError('incidental failure in '+label+': '+type(error).__name__+': '+str(error)) from error
        raise RuntimeError('incorrect acceptance in '+label)

    def batch_positive(self,mode):
        if mode=='check44':raw=self.fixtures['fixtures/batch44.check.bin'];objects=self.objects
        else:raw=self.fixtures['fixtures/batch2.'+('payload.bin' if mode=='payload' else 'check.bin')];objects=self.toy_objects
        offered=deepcopy(objects);before=deepcopy(offered)
        result=getattr(self.module,'_batch_payloads' if mode=='payload' else '_batch_metadata')(raw,offered)
        same(result,self.toy_payloads if mode=='payload' else None,'independent parsed batch product')
        same(offered,before,'batch expected objects unchanged')
        self.batch_positive_calls+=1

    def run(self):
        need(len(self.packet['refusals'])==116 and len(self.batch['refusals'])==53 and len(self.batch['process_result_controls'])==4 and len(self.copies)==6,'nonempty exact frozen cohort counts')
        self.positive();self.report['original_positive']=dict(id=self.packet['positive']['id'],outcome='accepted-complete-profile')
        for case in self.packet['refusals']:
            self.positive();self.reset()
            if case['layer']=='offered-profile':
                value=mutate_json(self.profile,case['changes']);before=deepcopy(value)
                row=self.refusal(case['id'],lambda:self.module.verify_offered_profile(self.root,value),case['expected_category'])
                same(value,before,'refused offered input unchanged')
                need(len(self.git.calls) in (0,2),'offered refusal addressed-call boundary')
            else:
                self.git.raw=external_case(case,self.fixtures,self.original)
                row=self.refusal(case['id'],lambda:self.module.approved(self.root),case['expected_category'])
                need(len(self.git.calls)==1,'fixed record refuses before batch/projection')
            row['adjacent_positive_ordinal']=self.positive_calls
            row['fake_Git_reads']=len(self.git.calls);self.report['metadata'].append(row)
        need(len(self.batch['positive_fixtures'])==3,'three frozen batch positives')
        for case,mode in zip(self.batch['positive_fixtures'],('check44','check','payload')):
            self.batch_positive(mode);self.report['batch_positives'].append(dict(id=case['id'],mode=mode,outcome='accepted-exact-products'))
        for case in self.batch['refusals']:
            mode=case['mode'];self.batch_positive(mode)
            objects=self.objects if mode=='check44' else self.toy_objects
            raw=mutate_batch(case,self.fixtures,objects)
            method=getattr(self.module,'_batch_payloads' if mode=='payload' else '_batch_metadata')
            row=self.refusal(case['id'],lambda:method(raw,deepcopy(objects)))
            row['adjacent_batch_positive_ordinal']=self.batch_positive_calls
            row['descriptive_obligation']=case['expected_category'];self.report['batch_refusals'].append(row)
        for case in self.batch['process_result_controls']:
            trials=[]
            for stage in (0,1):
                self.positive();self.reset();self.git.result_fault=(stage,case)
                row=self.refusal(case['id']+'/'+('approval' if stage==0 else 'batch-check'),lambda:self.module.approved(self.root))
                row['adjacent_positive_ordinal']=self.positive_calls
                need(len(self.git.calls)==stage+1,'process-result failure stage');trials.append(row)
            self.report['process_results'].append(dict(id=case['id'],trials=trials))
        for case in self.copies:
            self.positive();self.reset();which=case['mutate_return']
            adjacent=self.positive_calls
            if which is not None:
                returned=self.module.approved(self.root)
                index=0 if which=='record' else 1
                mutate_return_in_place(returned[index],case['changes'])
                self.positive()
            else:
                offered=mutate_json(self.profile,case['changes']);before=deepcopy(offered)
                if case['changes']:
                    self.refusal(case['id'],lambda:self.module.verify_offered_profile(self.root,offered),'external-member-approval')
                else:same(self.module.verify_offered_profile(self.root,offered),None,'copy positive success')
                same(offered,before,'copy/input preserved')
            self.report['copies'].append(dict(id=case['id'],outcome='preserved',adjacent_positive_ordinal=adjacent))
        self.report['adjacent_complete_positive_calls']=self.positive_calls
        self.report['complete_batch_positive_calls']=self.batch_positive_calls
        self.report['fake_Git_reads']=self.git.total_calls


def verify_independent_fixtures(fixtures):
    raw=fixtures['APPROVAL-ORIGINAL.json'];need((len(raw),blob(raw))==(APPROVAL['bytes'],APPROVAL['blob']),'original external object')
    original=json.loads(raw);tab=fixtures['fixtures/equal-length-equal-parsed-unselected.json']
    need(raw[2]==32 and tab==raw[:2]+b'\t'+raw[3:] and len(tab)==len(raw),'exact TAB counterexample')
    same(json.loads(tab),original,'equal parsed TAB object');need(blob(tab)!=APPROVAL['blob'],'TAB is unselected')
    address=fixtures['fixtures/equal-profile-old-authored-sites-address.json'];changed=json.loads(address)
    need(len(address)==15882 and blob(address)=='c3b6a3e022acf2bae823466d28abe37659a833e5','real provenance counterexample bytes')
    need(original['members'][1]['module']=='surface.compiler.authored_sites','authored_sites fixed row')
    same(changed['members'][1]['git'],'5408a710bedab77964115d64e59d782ee22d65cc','historical authored_sites address')
    changed['members'][1]['git']='ba0f27482f8a913a232a682c556bafc95e1cc716';same(changed,original,'only external address changed')
    expected=json.loads(fixtures['EXPECTED-PROFILE.json'])
    projected=dict(schema='vive-captured-profile/1',namespaces=original['namespaces'],entrypoint=original['entrypoint'],members=[dict(module=r['module'],path=r['logical'],package=r['package'],blob=r['blob']) for r in original['members']])
    same(projected,expected,'independent full four-field projection')


def main(args):
    selection=selected()  # Refuse while unbound, before source loading/output.
    root=args.root;need(root.is_absolute() and root==root.resolve(strict=True),'canonical root')
    output=args.output
    need(output.is_absolute() and output==output.resolve() and output.parent.is_dir()
         and not output.is_relative_to(root) and output.suffix=='.json'
         and not os.path.lexists(output),'fresh absolute external output')
    fixtures=data(root);verify_independent_fixtures(fixtures)
    source=read(root/selection['path'],(selection['bytes'],selection['blob']))
    effects=Effects();sys.addaudithook(effects.audit)
    report=dict(schema='parser95df-independent-recipe-controls/1',status='running',optimization=sys.flags.optimize,
                selected_recipe=selection,data_manifest=dict(bytes=MANIFEST[0],blob=MANIFEST[1]),metadata=[],batch_positives=[],batch_refusals=[],process_results=[],copies=[],guards=effects.counts,
                actual_processes=0,actual_Git_processes=0,encoding_calls=0,profile_identity_computations=None,first_failure=None,
                profile_identity_scope='No profile identity is required or returned. Capture/encoder calls are guarded; there is no independent identity-computation telemetry.',
                batch_categories='Descriptive obligations; every batch/process refusal must be an explicit nonempty ValueError. Ordinary categories are exact.',
                limits='Fake Git and inert protocol data only. No capture, source/member import, actual Git, encoding, installation, query, Source/Core/native or performance qualification.')
    module=types.ModuleType('_independent_parser95df_recipe');module.__file__=str(root/selection['path'])
    need(module.__name__ not in sys.modules,'fresh isolated recipe module');sys.modules[module.__name__]=module
    originals={};aliases={};runner=None
    try:
        effects.active=True
        exec(compile(source,module.__file__,'exec',dont_inherit=True),module.__dict__)
        need(module.subprocess is subprocess,'known stdlib process module')
        need(all(callable(getattr(module,n,None)) for n in ('approved','verify_offered_profile','capture','_batch_metadata','_batch_payloads')),'fixed recipe API')
        runner=Runner(module,root,fixtures,effects,report)
        originals=dict(run=subprocess.run,encode=base64.b64encode,capture=module.capture,compile=builtins.compile,execute=builtins.exec)
        subprocess.run=runner.git.run
        base64.b64encode=lambda *a,**k:effects.deny('encoder')
        module.capture=lambda *a,**k:effects.deny('capture')
        builtins.compile=lambda *a,**k:effects.deny('dynamic_execution')
        builtins.exec=lambda *a,**k:effects.deny('dynamic_execution')
        replacements=[(originals['run'],subprocess.run),(originals['encode'],base64.b64encode),
                      (originals['compile'],builtins.compile),(originals['execute'],builtins.exec)]
        for name,value in list(module.__dict__.items()):
            for previous,replacement in replacements:
                if value is previous:aliases[name]=value;module.__dict__[name]=replacement
        runner.run()
        need(all(type(v) is int and v==0 for v in effects.counts.values()),'all effects stay zero')
        report['status']='passed-pure-independent-recipe-controls'
    except BaseException as error:
        report['status']='failed-preserve-first';report['first_failure']=dict(type=type(error).__name__,message=str(error))
    finally:
        effects.active=False
        if originals:
            subprocess.run=originals['run'];base64.b64encode=originals['encode'];module.capture=originals['capture'];builtins.compile=originals['compile'];builtins.exec=originals['execute']
            module.__dict__.update(aliases)
        sys.modules.pop(module.__name__,None)
    # Guarded source/data are rechecked after restoring only the fake effects.
    same(read(root/selection['path'],(selection['bytes'],selection['blob'])),source,'recipe source unchanged')
    read(root/DATA/'MANIFEST.json',MANIFEST)
    for path,raw in fixtures.items():same(read(root/DATA/path),raw,'independent packet unchanged')
    raw=(json.dumps(report,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with output.open('xb') as stream:stream.write(raw)
    need(report['status']=='passed-pure-independent-recipe-controls','pure controls failed; preserve report')
    print(json.dumps(dict(status=report['status'],metadata=116,batch=53,process_result_rows=4,copy_rows=6),sort_keys=True))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--root',type=Path,required=True);parser.add_argument('--output',type=Path,required=True)
    main(parser.parse_args())
