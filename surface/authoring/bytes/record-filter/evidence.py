#!/usr/bin/env python3
"""Unrun saved-consistency reader, not execution authentication. No producer/compiler imports.

Use --report RESTORED/report.json --artifacts RESTORED --source-revision FULL7fa
--cases FROZEN/cases.json --map ORIGINAL_PREFIX=RESTORED_PREFIX as needed for
every external protected input. The original run prefix is mapped automatically.
Optional --failed-report and --failed-retirement inspect the separate47-command
failure/retirement history; neither contributes to the completed baseline totals.
No live-path fallback or current installed-tool/inode requirement is permitted.
"""
import argparse, hashlib, json, os, re, stat
from pathlib import Path, PurePosixPath

CASES_BLOB='95416e0519609fe0e9e3a6bf63cf7ebcf953cdad'
APPROVAL='e4d45d7ebb4b3acfb9e98a5c4489e60598555f0e'
BUILD='ab2abe19561b66705c342876053edaedc9932f82'
TOOLS={'vive':(174091544,'977a31fa131b5fbb006ed62fe63b2572b9176858'),'declarations':(37524232,'60d9a2c3ef9fa8294dd6c590038053eedba011cd'),'nativeC':(171914696,'91197af87b2cdf5d80c917617294439378d7d10f')}
MODES=('O0','O2','sanitized');PLACEMENTS=('left','right')
FLAGS={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
OMIT=['misaligned-out-0','misaligned-out-1','misaligned-out-2']
TABLE=[('run','values','',[0],True,[1,0,0],None),('run','values','0107',[0],True,[0,0,0],None),
 ('run','values','0107',[1],True,[1,1,7],None),('run','fault-on-255','00ff',[1],True,[1,0,0],None),
 ('run','values','010a00ff01000114',[4],True,[1,3,30],None),('run','values','0100010101c801fe',[4],True,[1,4,455],None),
 ('run','values','02ff0107',[2],True,[0,1,0],None),('run','values','010700ff09ff0103',[4],True,[0,1,0],None),
 ('run','values','010700',[2],True,[0,0,0],None),('run','values','010700ff00',[2],True,[0,0,0],None),
 ('run','values','01c801c801c80101',[4],False,[],None),('probe','values','9901',[1,3],False,[],None),
 ('probe','values','0107',[1,1],True,[0,2,0],None),('run','read-refuses','0107',[1],True,[0,2,0],None),
 ('run','word-256','0107',[1],False,[],None),('run','read-faults','0107',[1],False,[],{'source_procedure':'read_first','line':2})]

def need(value,message):
    if not value:raise ValueError(message)
def same(a,b,message):
    def equal(x,y):
        if type(x) is not type(y):return False
        if isinstance(x,dict):return x.keys()==y.keys() and all(equal(x[k],y[k]) for k in x)
        if isinstance(x,(list,tuple)):return len(x)==len(y) and all(equal(v,w) for v,w in zip(x,y))
        return x==y
    need(equal(a,b),message)
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def raw(path):
    path=Path(path);need(path.is_absolute() and path.resolve()==path,'noncanonical saved path')
    fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW)
    with os.fdopen(fd,'rb') as stream:
        s=os.fstat(stream.fileno());need(stat.S_ISREG(s.st_mode) and s.st_size<=64*1024*1024,'nonregular/oversize saved file');data=stream.read(64*1024*1024+1)
    need(len(data)==s.st_size,'saved file size changed');return data
def decode(data):
    def pairs(items):
        result={}
        for k,v in items:need(k not in result,'duplicate JSON key');result[k]=v
        return result
    def refuse(v):raise ValueError('noninteger JSON '+v)
    return json.loads(data,object_pairs_hook=pairs,parse_float=refuse,parse_constant=refuse)

def interface(language,entry):
    def f(name,kind,live=True,error=True,val=False):return dict(name=name,ty=dict(kind=kind),entry=live,ok=True,err=error,loanFrom=None,**({'valueInput':True} if val else {}))
    def proc(name,fields):return dict(name=name,params=[],orderParams=[],keyParams=[],formals=fields)
    providers=[proc(n,[f('input','bytes'),f('value','word',False,False)]) for n in ('read_first','read_size')]
    if language=='provider':roots=[]
    elif language=='Core':roots=[proc(n,[f('input','bytes'),*[f(k,'word',val=True) for k in (['records'] if n=='run' else ['first','last'])],*[f(k,'word',False,False) for k in ('tag','count','total')]]) for n in ('run','probe')]
    else:roots=[proc('surface_export',[f('v3','bytes'),*[f('v'+str(4+i),'word') for i in range(1 if entry=='run' else 2)],*[f('v'+str(i),'word',False,False) for i in range(3)]])]+[proc('surface_fn_'+str(i),[f('v2','bytes'),f('v0','word'),f('v1','word')]) for i in range(1,3 if entry=='run' else 2)]
    return dict(procedures=roots+providers,nominals=[])

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('report','artifacts','cases'):p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--source-revision',required=True);p.add_argument('--map',action='append',default=[])
    p.add_argument('--failed-report',type=Path);p.add_argument('--failed-retirement',type=Path);a=p.parse_args()
    need(re.fullmatch('7faebd77c[0-9a-f]{31}',a.source_revision),'require Root-selected full baseline pin')
    d=decode(raw(a.report));cdata=raw(a.cases);same(blob(cdata),CASES_BLOB,'wrong369 frozen oracle');packet=decode(cdata)
    same([d[k] for k in ('status','source_revision','behavior_status','cleanup_complete','first_failure','model_requests')],['passed-bounded-byte-record-qualification',a.source_revision,'passed',True,None,0],'not completed baseline')
    need(re.fullmatch('369ba76b7[0-9a-f]{31}',d['contract_revision']),'wrong frozen contract revision')
    same(len(packet['cases']),16,'sixteen literals')
    for i,(case,expected) in enumerate(zip(packet['cases'],TABLE),1):same((case['entry'],case['provider'],case['hex'],case['inputs'],case['expected']['ok'],case['expected']['words'],case['expected']['fault']),expected,'manual B%02d'%i)
    need(d['owned_outputs'][0].endswith('/calibration/calibration-O0.bin'),'missing first planned output');logical=d['owned_outputs'][0].rsplit('/calibration/',1)[0]
    mappings=[(logical,a.artifacts.absolute())]+[(x.split('=',1)[0],Path(x.split('=',1)[1]).absolute()) for x in a.map]
    def physical(name):
        need(type(name) is str and name.startswith('/') and '..' not in PurePosixPath(name).parts,'unsafe logical path')
        found=[(k,v) for k,v in mappings if name==k or name.startswith(k+'/')];need(found,'missing explicit saved-path map: '+name)
        k,v=max(found,key=lambda x:len(x[0]));return v/name[len(k):].lstrip('/')
    def record(meta):
        data=raw(physical(meta['path']));same([len(data),blob(data)],[meta['bytes'],meta['blob']],'saved bytes/blob');return data
    need(a.report.resolve().is_relative_to(a.artifacts.resolve()),'report outside restored artifacts')
    for meta in d['inputs']:record(meta)
    same(d['final_tools'],d['tools'],'final tool records changed');same(len(d['tools']),7,'three Core/four host tools');same(d['build_approval']['revision'],APPROVAL,'external approval');same(d['build_approval']['build_revision'],BUILD,'actual build')
    for name,expected in TOOLS.items():
        rows=[r for r in d['tools'] if r['path'].endswith('/core/.lake/build/bin/'+name)];same(len(rows),1,'required tool');same((rows[0]['bytes'],rows[0]['blob']),expected,'approved historical tool object')
    core=next(r['path'].rsplit('/.lake/build/bin/vive',1)[0] for r in d['tools'] if r['path'].endswith('/core/.lake/build/bin/vive'))
    commands={r['label']:r for r in d['commands']};same(len(commands),len(d['commands']),'duplicate actor');used=[]
    def actor(label):
        need(label not in used,'duplicate expected actor');used.append(label);r=commands[label]
        for key in ('stdout','stderr'):same(r[key]['path'],logical+'/streams/'+label+'/'+key+'.bin','actor/stream association')
        need(r['outcome']=='completed' and type(r['returncode']) is int and r['returncode']==0,'incomplete/nonzero actor');out=record(r['stdout']);same(record(r['stderr']),b'','actor stderr');return out
    refs=[];natives=[];hosts=[];outputs=[]
    host_path=next(r['path'] for r in d['inputs'] if r['path'].endswith('/host-cases.json'));host=decode(raw(physical(host_path)))
    adoption=decode(raw(physical(host_path.replace('host-cases.json','host-adoption.json'))));same(adoption['omit'],OMIT,'explicit host adoption');same(adoption['host_observations'],120,'host adoption count')
    host_cases=[x for x in host['cases'] if x not in OMIT];same(len(host['cases']),13,'original host cases');same(len(host_cases),10,'retained host cases');same(host['baseline_words'],dict(run=[1,1,7],probe=[0,2,0]),'B03/B13 baselines')
    leaf=dict(id='leaf-255',hex='ff',inputs=[],expected=dict(ok=False,words=[],fault=dict(source_procedure='read_first',line=5)))
    groups=[('calibration','read_first','fault-on-255',[leaf])]
    for language,route in (('Source','inline'),('Source','shared'),('Core','manual')):
        for provider in ('values','fault-on-255','read-refuses','word-256','read-faults'):
            for entry in ('run','probe'):
                rows=[r for r in packet['cases'] if (r['provider'],r['entry'])==(provider,entry)]
                if rows:groups.append((language+'-'+route+'-'+provider+'-'+entry,entry,provider,rows))
    for label,entry,provider_kind,rows in groups:
        directory=logical+'/calibration' if label=='calibration' else logical+'/jobs/'+label;provider=directory+'/provider.vive';program=provider if label=='calibration' else directory+'/client.vive'
        same(raw(physical(provider)),packet['providers'][provider_kind]['source'].encode(),'exact provider literal')
        actor(label+'-provider-check')
        if label!='calibration':
            for suffix,target in (('-provider-snapshot',provider),('-Core-snapshot',program)):
                if suffix=='-Core-snapshot':
                    if label.startswith('Source-'):
                        same(decode(actor(label+'-Source-check')),dict(status='checked',profile='scalar-0-readonly-bytes',functions=6,core_admission='not-run'),'exact Source check');same(decode(actor(label+'-api')),decode(raw(physical(host_path.replace('host-cases.json','source-api.json')))),'complete API');actor(label+'-emit')
                    actor(label+'-Core-check')
                snapshot=decode(actor(label+suffix));paths=[target] if target==provider else [target,provider]
                same(sorted(snapshot),['entry','interface','sources','version'],'complete snapshot keys');same([snapshot['version'],snapshot['entry'],snapshot['sources']],[1,target,[[x,raw(physical(x)).decode()] for x in paths]],'exact ordered source/provider association');same(snapshot['interface'],interface('provider' if target==provider else 'Core' if label.startswith('Core-') else 'Source',entry),'complete typed interface')
        inputs=directory+'/'+label+'-inputs.json';same(decode(raw(physical(inputs))),[dict(id=r['id'],bytes=list(bytes.fromhex(r['hex'])),inputs=r['inputs'],ok=r['expected']['ok'],words=r['expected']['words']) for r in rows],'literal Reference stimulus')
        same(commands[label+'-Reference']['argv'][-3:],[program,'surface_export' if label.startswith('Source-') else entry,inputs],'Reference entry/source/input association')
        actual=decode(actor(label+'-Reference'));expected=[]
        for row in rows:
            message=None;fault=row['expected']['fault']
            if fault:
                sites=[x for x in actual['fault_sites'] if x['source_procedure']==fault['source_procedure'] and x['location']==provider+':'+str(fault['line'])];same(len(sites),1,'exact provider Fault anchor');message=sites[0]['location']+": fault in procedure '"+sites[0]['procedure']+"'"
            expected.append(dict(id=row['id'],ok=row['expected']['ok'],words=row['expected']['words'],fault=message,unchanged_memory=True,allocations=0))
        same(actual,dict(cases=len(rows),fault_sites=actual['fault_sites'],observations=expected),'Reference literals');refs.append(dict(label=label,actual=actual))
        width=0 if label=='calibration' else 1 if entry=='run' else 2;symbol=('vive_record_leaf','vive_record_run','vive_record_probe')[width]
        same(commands[label+'-export']['argv'],[core+'/.lake/build/bin/nativeC','export',program,'surface_export' if label.startswith('Source-') else entry,symbol],'typed export association');export=actor(label+'-export')
        cfile=directory+'/'+label+'.c';same(raw(physical(cfile)),b'#define _GNU_SOURCE\n'+export+('\n#include "'+host_path.replace('host-cases.json','observer.c')+'"\n').encode(),'same-TU C export/observer source')
        for mode in MODES:
            binary=directory+'/'+label+'-'+mode+'.bin';same(commands[label+'-'+mode+'-build']['argv'],[d['tools'][-1]['path'],'-std=c11',*FLAGS[mode],'-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types','-DRECORD_SCALARS='+str(width),'-I',core+'/runtime',cfile,'-o',binary],'actual mode/arity/typed build');actor(label+'-'+mode+'-build');outputs.append(binary)
            for placement in PLACEMENTS:
                for row in rows:
                    same(commands[label+'-'+mode+'-'+placement+'-'+row['id']]['argv'],[directory+'/'+label+'-'+mode+'.bin','observe',row['hex'],*map(str,row['inputs']),placement],'native stimulus and binary association')
                    value=decode(actor(label+'-'+mode+'-'+placement+'-'+row['id']));same(value,dict(ok=row['expected']['ok'],words=row['expected']['words'],trace=[]),'native literal');natives.append(dict(label=label,mode=mode,placement=placement,id=row['id'],actual=value))
            if label.startswith('Source-inline-values-'):
                for placement in PLACEMENTS:
                    for case in host_cases:
                        same(commands[label+'-'+mode+'-host-'+placement+'-'+case]['argv'],[binary,'host',case,placement],'host binary/stimulus association')
                        value=decode(actor(label+'-'+mode+'-host-'+placement+'-'+case));same(value,dict(kind='host',case=case,placement=placement,baseline_ok=True,baseline_words=host['baseline_words'][entry],ok=False,unchanged_outputs=True,unchanged_input=True),'host refusal/baseline');hosts.append(dict(label=label,mode=mode,actual=value))
    same(used,[r['label'] for r in d['commands']],'exact618 ordered commands');same(len(used),618,'command total');same(d['reference'],refs,'Reference ledger');same(d['native'],natives,'native ledger');same(d['host'],hosts,'host ledger')
    same([sum(x['actual']['cases'] for x in refs),len(natives),len(hosts),len(outputs)],[49,294,120,57],'baseline matrix');same(d['owned_outputs'],outputs,'owned output plan')
    same([r['path'] for r in d['built_outputs']],outputs,'57 persisted build identities');same(len(d['cleanup']),57,'57 cleanup rows')
    same(d['native_binaries'],57,'published binary count');same(d['retired_allocated_bytes'],sum(x['allocated_bytes'] for x in d['cleanup']),'retired allocation ledger')
    for built,cleanup in zip(d['built_outputs'],d['cleanup']):
        need(len(built['identity'])==8 and all(type(x) is int for x in built['identity']) and built['identity'][2]==built['bytes']>0 and stat.S_ISREG(built['identity'][5]) and built['identity'][7]==1 and re.fullmatch('[0-9a-f]{40}',built['blob']),'malformed persisted ELF identity')
        same(cleanup['path'],built['path'],'cleanup order');same(cleanup['snapshot'],built,'persisted build/retire identity');need(cleanup['completed'] is True and cleanup['absent'] is True and cleanup['consumers']==[],'retirement incomplete');need(not os.path.lexists(physical(built['path'])),'restored executable present')
    failed=False
    if a.failed_report or a.failed_retirement:
        need(a.failed_report and a.failed_retirement,'pair separate failed history and retirement');old=decode(raw(a.failed_report));ret=decode(raw(a.failed_retirement))
        same(old['status'],'failed-byte-record-qualification','original status preserved');same(old['source_revision'],'e75416cadd90ef06e47158fb29a6eaca5ae8f820','original failed producer');same(len(old['commands']),47,'original47 actors');same(old['commands'][-1]['label'],'Source-inline-values-run-O0-host-left-misaligned-out-0','original first target cause')
        same(old['first_failure'],dict(type='ValueError',message='Source-inline-values-run-O0-host-left-misaligned-out-0 failed: byte-record observer failure 4\n'),'exact original observer failure');same(old['cleanup_failure'],dict(type='ValueError',message='cannot verify output consumer /proc/41139'),'original cleanup refusal')
        for i,cmd in enumerate(old['commands']):
            need(cmd['outcome']=='completed' and type(cmd['returncode']) is int and cmd['returncode']==(4 if i==46 else 0),'failed-history actor');record(cmd['stdout']);record(cmd['stderr'])
        same(ret['status'],'retired-four-owned-failed-run-binaries','separate followup status');same(ret['producer'],old['source_revision'],'followup producer');same(ret['original_first_failure'],old['first_failure'],'original failure preserved');same(ret['original_cleanup_failure'],old['cleanup_failure'],'original cleanup failure preserved');same(ret['helper_source_blob'],'9bbbe0ad968c04bb5d605d8ee414358186b7bc2c','retirement helper')
        same([x['path'] for x in ret['files']],old['owned_outputs'],'four owned failed outputs');same(len(ret['files']),4,'four followup rows')
        for row in ret['files']:need(row['absent'] is True and len(row['identity'])==6 and not os.path.lexists(physical(row['path'])),'failed-run output present')
        failed=True
    print(json.dumps(dict(status='passed-saved-byte-record-consistency',commands=618,Reference=49,native=294,host=120,retired=57,separate_failed_history=failed,limits='No replay/authentication/current-tool or historical-inode proof. Native memory/sentinel assertions are recorded observer success, not independently serialized physical arrays.'),sort_keys=True))

if __name__=='__main__':main()
