#!/usr/bin/env python3
"""Saved consistency only: explicit Root-selected bytes, no execution authentication."""
import sys
sys.dont_write_bytecode = True
import argparse
import builtins
import copy
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path, PurePosixPath
import stat

PUBLIC='surface/tests/context/scope-origins/captured/'
OLD_GIT='c4dac579da31a89c296c5c837301d8c488a2da61'
OLD_BLOB='ca5c698d1faa53d4b18c6da1042201a0eb9e4ad1'
READER_GIT='c0cfd19998398ba0b535ae3b0b065fc9826fd6a2'
READER_BLOB='418ea17a97b60eb91fbbffea9aa2780e47b6a65a'
MANUAL_BLOB='b5a4d41f4ce17f28466e250a03b608b57c50afc2'
ATTEMPTS=[]
def deny(event,args):
    if event in ('subprocess.Popen','os.system','os.posix_spawn','os.fork','os.exec','socket.connect'):
        ATTEMPTS.append(event);raise ValueError('forbidden process/network operation: '+event)
sys.addaudithook(deny)
_import=builtins.__import__
def guarded_import(name,*args,**kwargs):
    if name=='surface' or name.startswith('surface.') or name in ('worker','replay','captured_loader'):
        ATTEMPTS.append(name);raise ValueError('forbidden language/worker/encoder import')
    return _import(name,*args,**kwargs)
builtins.__import__=guarded_import

def need(value,message):
    if not value:raise ValueError(message)
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def same_bytes(left,right):
    need(type(left) is bytes and type(right) is bytes and left==right,'saved byte record differs')
def wire(value):return (json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)+'\n').encode()
def read(path):
    need(path.is_absolute() and path==path.resolve(strict=True) and not path.is_symlink(),'canonical regular file required')
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_CLOEXEC|getattr(os,'O_NOFOLLOW',0)),'rb') as f:
        a=os.fstat(f.fileno());need(stat.S_ISREG(a.st_mode) and a.st_size<=32*1024*1024,'unbounded/nonregular saved data')
        raw=f.read();b=os.fstat(f.fileno())
    keys=lambda s:(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode)
    need(keys(a)==keys(b)==keys(path.stat()) and len(raw)==a.st_size,'saved file changed while read');return raw
def decode(raw):
    def pairs(rows):
        value={}
        for k,v in rows:need(k not in value,'duplicate JSON field');value[k]=v
        return value
    def number(s):
        v=float(s);need(math.isfinite(v),'nonfinite JSON');return v
    return json.loads(raw,object_pairs_hook=pairs,parse_float=number,parse_constant=lambda s:need(False,'nonfinite JSON'))
def helper(path,expected,name):
    raw=read(path);need(blob(raw)==expected,'Root-selected helper bytes differ')
    need(name not in sys.modules,'reused data helper')
    module=importlib.util.module_from_spec(importlib.util.spec_from_file_location(name,path));sys.modules[name]=module
    exec(compile(raw,str(path),'exec',dont_inherit=True),module.__dict__);return module

def mutations(spec,reply):
    value=copy.deepcopy(reply);value['result']['facts']['live'][0]=copy.deepcopy(value['result']['facts']['name_resolution']['h'])
    yield 'owner-shadow',value,'facts'
    for name in spec['descriptor_components']:
        value=copy.deepcopy(reply);del value['result']['dependencies'][name];yield 'remove-'+name,value,'dependencies'
    for row in spec['descriptor_leaf_operations']:
        value=copy.deepcopy(reply);parent=value['result']['dependencies']
        for key in row['path'][:-1]:parent=parent[key]
        key=row['path'][-1];v=parent[key];need(type(v).__name__==row['original_type'],'mutation preimage type')
        if row['operation']=='not':need(type(v) is bool,'Boolean mutation');parent[key]=not v
        elif row['operation']=='add1':need(type(v) is int,'integer mutation');parent[key]=v+1
        else:need(row['operation']=='append!' and type(v) is str,'string mutation');parent[key]=v+'!'
        yield 'leaf-'+'.'.join(map(str,row['path'])),value,'dependencies'

def inspect(a,summary):
    raw=read(a.report);need(blob(raw)==a.report_blob,'externally selected report differs');r=decode(raw)
    summary['producer_first_failure']=copy.deepcopy(r.get('first_failure'));summary['producer_status']=r.get('status')
    summary['producer_counts']={k:copy.deepcopy(r.get(k)) for k in ('calibrations_completed','calibrations_validated','workers_completed','workers_validated','saved_reader_calls')}
    need(r.get('status')=='passed-selected-ordinary-subset' and r.get('first_failure') is None and r.get('failures')==[],
         'producer did not complete; preserve its entire first failure, no passing inspection')
    need([a.reader_git,a.reader_blob,a.manual_blob]==[READER_GIT,READER_BLOB,MANUAL_BLOB],'unknown reader/manual authority')
    same=lambda x,y:reader_module.same(x,y,'saved-consistency')
    reader_module=helper(a.reader,a.reader_blob,'_saved_ordinary_data_reader');reader=reader_module.Reader(a.repository)
    old_module=helper(a.old_reader,OLD_BLOB,'_saved_original_data_reader');old=old_module.Receiver(a.repository)
    same(r['source_revision'],a.producer)
    authority=[x for x in r['inputs'] if x['path']==PUBLIC+'ordinary/check.py' and x['git']==a.producer]
    need(len(authority)==1 and authority[0]['blob']==a.controller_blob,'producer source record differs from Root selection')
    mraw=read(a.manual);need(blob(mraw)==a.manual_blob,'Root-selected manual fixture differs');manual=decode(mraw)
    for row in manual['workers']:
        for key in ('artifact','build_record'):
            v=row['sent_request'][key]
            if v.startswith('$VIVE_ROOT/'):row['sent_request'][key]=str(a.repository)+v[len('$VIVE_ROOT'):]
        inner=row['reply'].get('result',{})
        if inner.get('status')=='collected-internal-captured-bridge':
            query=inner['dependencies']['query']
            for key in ('requested_artifact','requested_build_record'):
                v=query[key]
                if v.startswith('$VIVE_ROOT/'):query[key]=str(a.repository)+v[len('$VIVE_ROOT'):]
    expected={(x['case_id'],x['mode']):x for x in manual['workers']};need(len(expected)==40,'complete manual40 required')
    origin=PurePosixPath(a.origin_artifacts);need(origin.is_absolute() and '..' not in origin.parts and str(origin)==a.origin_artifacts,'canonical original run label required')
    files={}
    for row in r['files']:
        path=PurePosixPath(row['path'])
        if path.is_relative_to(origin):
            rel=path.relative_to(origin).as_posix();need(rel not in files,'duplicate retained run-local file');files[rel]=row
    def saved(rel):
        need(rel in files,'missing declared retained file: '+rel);p=a.artifacts/rel;raw=read(p);row=files[rel]
        same([len(raw),blob(raw),stat.S_IMODE(p.stat().st_mode)],[row['bytes'],row['blob'],stat.S_IMODE(row['identity'][-1])]);return raw
    plan=[dict(kind='calibration',case=n) for n in ('C-good-Reader','C-bogus-Core65')]
    plan += [dict(kind='worker',mode=mode,case=name) for mode in (0,1) for name in reader.case_ids()]
    same(r['actor_plan'],plan);same(len(r['actors']),42)
    same([r[k] for k in ('planned_calibrations','planned_workers','source_predicted_worker_query_attempts')],[2,40,36])
    runtime=reader._runtime;selected=reader._selection;installed=a.repository/selected['original_corpus']['directory']/'installation'
    manifest=(json.dumps(r['installation'],sort_keys=True,indent=2,ensure_ascii=False,allow_nan=False)+'\n').encode()
    same(blob(manifest),selected['installation']['manifest_blob'])
    for index,(actor,spec) in enumerate(zip(r['actors'],plan)):
        same(sorted(actor),sorted([*spec,'argv','cwd','environment','index','outcome','validated','returncode','stdout_bytes','stderr_bytes']))
        for k,v in spec.items():same(actor[k],v)
        same([actor['index'],actor['outcome'],actor['validated']],[index,'completed',True])
        folder=('calibration/'+spec['case'] if index<2 else 'mode-'+str(spec['mode'])+'/'+spec['case'])
        stdout,stderr=saved(folder+'/stdout.bin'),saved(folder+'/stderr.bin')
        same([actor['stdout_bytes'],actor['stderr_bytes']],[len(stdout),len(stderr)])
        if index<2:
            exp=reader.expected_calibration(spec['case'])
            same(decode(saved(folder+'/input.json')),exp);same_bytes(saved(folder+'/provider.bin'),reader._raw[exp['provider_fixture']])
            reader.receive_calibration(spec['case'],argv=actor['argv'],cwd=actor['cwd'],environment=actor['environment'],rc=actor['returncode'],stdout=stdout,stderr=stderr)
        else:
            name,mode=spec['case'],spec['mode'];row=reader.worker_case(name);request=reader_module.request_json(saved(folder+'/request.json'))
            same(request,reader.expected_request(name));same(request,expected[(name,mode)]['sent_request'])
            same_bytes(saved(folder+'/request.json'),wire(request));same_bytes(saved(folder+'/inputs/source.bin'),reader._raw[row.get('fixture',row.get('source_fixture'))])
            for n,dep in enumerate(row.get('additional_files',())):same_bytes(saved(folder+'/inputs/dependency-'+str(n)+'.bin'),reader._raw[dep['fixture']])
            argv=[runtime['interpreter']['invocation'],'-I','-S','-B',*(['-O'] if mode else []),str(installed/'captured_loader.py'),str(installed/'profile.json'),str(installed/'bundle.json'),str(origin/folder/'request.json')]
            same([actor['argv'],actor['cwd'],actor['environment']],[argv,str(a.repository),runtime['environment']])
            reader.receive_worker(name,mode,sent_request=request,rc=actor['returncode'],stdout=stdout,stderr=stderr)
            same(reader_module.decode_json(stdout),expected[(name,mode)]['reply']);same(actor['returncode'],expected[(name,mode)]['rc'])
    calls=[]
    def old_input(mode,name):
        prefix='old-inputs/mode-'+str(mode)+'/'+name
        return dict(case=name,mode=mode,request=old_module.strict_json(saved(prefix+'/request.json')),stdout=saved(prefix+'/stdout.bin'),stderr=saved(prefix+'/stderr.bin'))
    def old_call(item,label,offered=None,reason=None):
        raw=item['stdout'] if offered is None else offered;row=dict(label=label,mode=item['mode'],case=item['case'],expected_reason=reason,request_blob=blob(wire(item['request'])),stdout_blob=blob(raw))
        try:value=old.receive_success(item['case'],item['mode'],sent_request=item['request'],returncode=0,stdout=raw,stderr=item['stderr'])
        except old_module.ReceiverError as error:
            need(reason is not None and error.reason==reason,'wrong saved refusal cause');row.update(outcome='refused',reason=reason);value=None
        else:need(reason is None,'saved corruption accepted');row['outcome']='validated'
        calls.append(row);return value
    spec=reader.old_corpus_spec()['N13'];same([len(spec['descriptor_components']),len(spec['descriptor_leaf_operations'])],[13,142])
    for mode in (0,1):
        before,after=old_input(mode,'before/worker/2'),old_input(mode,'after/worker/2')
        left,right=old_call(before,'N05-before-positive'),old_call(after,'N05-after-positive')
        same(before['request'],after['request']);same(left.facts(),right.facts());need(left.source_blob!=right.source_blob,'N05 source identity did not differ')
        same_bytes(saved('saved/mode-'+str(mode)+'/N05-offered.bin'),before['stdout']);old_call(after,'N05-old-as-after',before['stdout'],'dependencies')
        shadow=old_input(mode,'shadow/run/5');same([len(shadow['stdout']),blob(shadow['stdout'])],[spec['positive_corpus']['stdout_bytes'],spec['positive_corpus']['mode'+str(mode)+'_stdout_blob']])
        count=0
        for label,changed,reason in mutations(spec,old_module.strict_json(shadow['stdout'])):
            old_call(shadow,'N13-positive:'+label);offered=saved('saved/mode-'+str(mode)+'/N13/'+str(count)+'.bin')
            same_bytes(offered,wire(changed));old_call(shadow,'N13-corrupt:'+label,offered,reason);count+=1
        same(count,156)
    same(len(calls),630);same(r['saved_controls'],calls);same(r['saved_reader_calls'],630)
    same([r[k] for k in ('calibrations_completed','calibrations_validated','workers_completed','workers_validated','checked_queries_reported')],[2,2,40,40,16])
    same(r['observed_inner_worker_query_count'],None)
    mode_counts=dict(completed=20,validated=20,positives=4,inner_refusals=15,budget_refusals=1,predicted_query_attempts=18,reported_checked_queries=8)
    same(r['modes'],{str(k):mode_counts for k in (0,1)})
    labels=['initial','ready']+[x for n in range(42) for x in ('before:'+str(n),'after:'+str(n))]+['final']
    same([x['label'] for x in r['guards']],labels)
    for x in r['guards']:same(x['full_external'],x['label'] in ('ready','before:0','after:0','before:1','after:1','final'))
    same([r['calibration_transport'][k] for k in ('git','blob')],['46cff39dce4bcf35f00d370b64d4aa16aa59b1d2','9ebfa535715f4a11695e1fa30e600beaa2ed59a6'])
    same(r['calibration_transport']['original']['path'],str(a.repository/runtime['query']['artifact']['path']))
    same(r['calibration_transport']['owned']['path'],reader.expected_calibration('C-good-Reader')['argv'][0])
    for name in ('original','owned'):
        row=r['calibration_transport'][name];same([row['bytes'],row['blob'],stat.S_IMODE(row['identity'][-1])],[37839408,'720751b17e2af30bb204c480952f007eec9962aa',0o644 if name=='original' else 0o700])
    actual=set()
    for p in a.artifacts.rglob('*'):
        need(not p.is_symlink(),'restored artifact symlink')
        if p.is_file():actual.add(p.relative_to(a.artifacts).as_posix())
    need(actual==set(files)|{'report.json'},'physical saved inventory differs');need(not ATTEMPTS,'forbidden consumer operation')
    summary.update(status='passed-saved-ordinary-consistency',actors=42,worker_records=40,raw_target_streams=84,saved_reader_calls=630,forbidden_attempts=ATTEMPTS,
        limits='Saved bytes/associations/claims only. No authentication of execution, producer guard/ELF/source freshness, historical inode reconstruction, inner-query PID counting or new fault/runtime qualification.')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('artifacts','report','repository','reader','old-reader','manual','output'):p.add_argument('--'+name,type=Path,required=True)
    for name in ('report-blob','producer','controller-blob','reader-git','reader-blob','manual-blob','origin-artifacts'):p.add_argument('--'+name,required=True)
    a=p.parse_args();summary=dict(status='failed-saved-consistency-inspection',producer_first_failure=None,authority={k:v for k,v in vars(a).items() if type(v) is str})
    for k,v in vars(a).items():
        if isinstance(v,Path):setattr(a,k,v.absolute())
    need(not a.output.exists() and a.output.parent==a.output.parent.resolve(),'fresh output path required')
    try:
        for name in ('report_blob','producer','controller_blob','reader_git','reader_blob','manual_blob'):
            v=getattr(a,name);need(len(v)==40 and all(c in '0123456789abcdef' for c in v),'full external object required')
        need(a.report==a.artifacts/'report.json' and a.artifacts==a.artifacts.resolve(strict=True),'selected report/artifact root differs')
        need(a.repository==a.repository.resolve(strict=True),'canonical metadata repository required')
        inspect(a,summary)
    except BaseException as error:
        summary['failure']=dict(type=type(error).__name__,message=str(error));a.output.write_text(json.dumps(summary,indent=2,allow_nan=False)+'\n');raise
    a.output.write_text(json.dumps(summary,indent=2,allow_nan=False)+'\n');print(json.dumps(summary,sort_keys=True))
if __name__=='__main__':main()
