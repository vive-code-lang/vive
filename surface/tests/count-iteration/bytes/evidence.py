#!/usr/bin/env python3
"""Saved Count x Bytes consistency reader; stdlib only, no replay/import of targets."""
import argparse,hashlib,json,os,re,stat
from pathlib import Path,PurePosixPath

BUILD='ab2abe19561b66705c342876053edaedc9932f82'
APPROVAL='e4d45d7ebb4b3acfb9e98a5c4489e60598555f0e'
BUILD_BLOB='e0fedba94e16c180c79aa40e4ba64581b2f1da64'
ORIGINAL_BLOB='95416e0519609fe0e9e3a6bf63cf7ebcf953cdad'
GUARDS_BLOB='1bb5ac49295eb62d1a5f0d038c5a13132ce75b96'
QUALIFY_BLOB='d8426488492a25bce870c1281a9f20b1deaa9183'
TOOLS={'vive':(174091544,'977a31fa131b5fbb006ed62fe63b2572b9176858'),'declarations':(37524232,'60d9a2c3ef9fa8294dd6c590038053eedba011cd'),'nativeC':(171914696,'91197af87b2cdf5d80c917617294439378d7d10f')}
MODES={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
TABLE=[('run','values','',[0],True,[1,0,0],None),('run','values','0107',[0],True,[0,0,0],None),('run','values','0107',[1],True,[1,1,7],None),('run','fault-on-255','00ff',[1],True,[1,0,0],None),
 ('run','values','010a00ff01000114',[4],True,[1,3,30],None),('run','values','0100010101c801fe',[4],True,[1,4,455],None),('run','values','02ff0107',[2],True,[0,1,0],None),('run','values','010700ff09ff0103',[4],True,[0,1,0],None),('run','values','010700',[2],True,[0,0,0],None),('run','values','010700ff00',[2],True,[0,0,0],None),('run','values','01c801c801c80101',[4],False,[],None),('probe','values','9901',[1,3],False,[],None),('probe','values','0107',[1,1],True,[0,2,0],None),('run','read-refuses','0107',[1],True,[0,2,0],None),('run','word-256','0107',[1],False,[],None),('run','read-faults','0107',[1],False,[],{'source_procedure':'read_first','line':2})]
GUARDS=[('AG01','run','values','00000000000000000000',[5]),('AG02','probe','values','000000000000000000000000000000000000',[17,17]),('AG03','run','size17','0107',[1]),('AG04','run','value7-to256','0107',[1])]
USES=[('U01',[('zero','',[0],True,[1,0]),('three-origins','102030',[3],True,[1,96]),('extent-not-proved-by-count','102030',[4],False,[])]),('U02',[('captured-three-skip-zero','102030',[3],True,[1,80])]),('U03',[('shadow-does-not-replace-index','1020',[2],True,[1,48])]),('U04',[('break-restores-root','102030',[3],True,[1,16]),('zero-trip-ordinary-empty-error','',[0],True,[0,0])])]
CORRESPONDENCE=dict(schema='count-bytes-core-docs-review/1',build_approval_git=APPROVAL,build_revision=BUILD,build_core_tree='aadd25d10ead975422d681ae5c2f12dcfaaf6209',reviewed_core_tree='9d64609c6ddfbd38352102d34a30b1ba3efd5ccc',changed_paths=[dict(path='core/spec/SPEC.html',before='ece5c29f3d98a3bc5ef7d2c707ca67302823d2bc',after='748e056169576a57695c7ea5c5f50f888286a28e'),dict(path='core/spec/SPEC.md',before='4ee55ff083ee78221fac0a158af86bac85ae969f',after='55dd5ea1416cd636f634f02ef46e2dad76a9f923')])
POLICY=dict(tracked_clean='before/after every actor',untracked_discovery='initial/final and every non-native actor; sampled, not continuous',native='exact completed pure observer ELF plus HEAD/tracked status/protected inputs/tools')
BASE='surface/authoring/bytes/record-filter';HERE='surface/tests/count-iteration/bytes'
RETIRE='surface/tests/resources/count-iteration/runtime.py';REFERENCE='surface/tests/libraries/borrowed-bytes/syntax/PositionReference.lean'

def need(value,message):
    if not value:raise ValueError(message)
def same(a,b,message):
    def equal(x,y):
        if type(x) is not type(y):return False
        if isinstance(x,dict):return x.keys()==y.keys() and all(equal(x[k],y[k]) for k in x)
        if isinstance(x,(list,tuple)):return len(x)==len(y) and all(equal(v,w) for v,w in zip(x,y))
        return x==y
    need(equal(a,b),message)
def blob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def raw(path):
    path=Path(path);need(path.is_absolute() and path.resolve()==path,'noncanonical saved path')
    fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW)
    with os.fdopen(fd,'rb') as stream:
        before=os.fstat(stream.fileno());need(stat.S_ISREG(before.st_mode) and before.st_size<=64*1024*1024,'nonregular/oversize saved file');data=stream.read(64*1024*1024+1);after=os.fstat(stream.fileno())
    identity=lambda s:(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode,s.st_uid,s.st_nlink)
    need(len(data)==before.st_size and identity(before)==identity(after),'saved file changed');return data
def decode(data):
    def pairs(rows):
        result={}
        for key,value in rows:need(key not in result,'duplicate JSON key');result[key]=value
        return result
    def refuse(value):raise ValueError('noninteger/nonfinite JSON '+value)
    return json.loads(data,object_pairs_hook=pairs,parse_float=refuse,parse_constant=refuse)
def interface(words=None,scalars=0,helpers=0):
    def f(name,kind,entry=True,error=True):return dict(name=name,ty=dict(kind=kind),entry=entry,ok=True,err=error,loanFrom=None)
    def proc(name,fields):return dict(name=name,params=[],orderParams=[],keyParams=[],formals=fields)
    providers=[proc(n,[f('input','bytes'),f('value','word',False,False)]) for n in ('read_first','read_size')]
    roots=[] if words is None else [proc('surface_export',[f('v'+str(words),'bytes'),*[f('v'+str(words+1+i),'word') for i in range(scalars)],*[f('v'+str(i),'word',False,False) for i in range(words)]])]+[proc('surface_fn_'+str(i),[f('v2','bytes'),f('v0','word'),f('v1','word')]) for i in range(1,helpers+1)]
    return dict(procedures=roots+providers,nominals=[])
def small_api(result):
    contract=dict(profile='scalar-0-readonly-bytes',module='count_bytes',domains=dict(Byte=[0,255],Count=[0,4],Pos=[0,4],Total=[0,1020]),functions=dict(run=dict(parameters=[['input','Bytes'],['n','Count']],result=result,access=dict(input='view'))),sums=dict(Field=[['Err',[]],['Ok',['Byte']]],Reply=[['Err',[]],['Ok',['Total']]]))
    return {**contract,'fingerprint':hashlib.sha256(json.dumps(contract,sort_keys=True,separators=(',',':')).encode()).hexdigest()}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('report','artifacts','packet','original','guards','review'):p.add_argument('--'+name,type=Path,required=True)
    for name in ('source-revision','fixture-revision','review-git','producer-blob','packet-blob','review-blob'):p.add_argument('--'+name,required=True)
    p.add_argument('--map',action='append',default=[]);a=p.parse_args()
    for name in ('source_revision','fixture_revision','review_git','producer_blob','packet_blob','review_blob'):need(re.fullmatch('[0-9a-f]{40}',getattr(a,name)),'Root-selected full Git object required: '+name)
    need(a.source_revision.startswith('4b67137d0') and a.fixture_revision.startswith('f2d8dde47'),'wrong frozen producer/fixture revision')
    d=decode(raw(a.report));packet=decode(raw(a.packet));original=decode(raw(a.original));extra=decode(raw(a.guards));review=decode(raw(a.review))
    for path,expected in ((a.packet,a.packet_blob),(a.original,ORIGINAL_BLOB),(a.guards,GUARDS_BLOB),(a.review,a.review_blob)):same(blob(raw(path)),expected,'externally selected frozen object')
    same([d[k] for k in ('schema','status','source_revision','fixture_revision','runtime_status','behavior_status','cleanup_complete','first_failure','model_requests','host_observations')],['count-bytes-runtime/1','passed-count-bytes-source-runtime',a.source_revision,a.fixture_revision,'passed','passed',True,None,0,0],'not completed selected runtime')
    need('cleanup_failure' not in d and d['oracle_revision']=='369ba76b76d914b21b18ddc15e53258346c1d1fb','wrong oracle/failure state');same(d['source_guard_policy'],POLICY,'guard policy')
    same(len(original['cases']),16,'original16');same(len(extra['cases']),4,'additive4')
    for i,(r,t) in enumerate(zip(original['cases'],TABLE),1):same(r['id'],'B%02d'%i,'original id');same((r['entry'],r['provider'],r['hex'],r['inputs'],r['expected']['ok'],r['expected']['words'],r['expected']['fault']),t,'original manual literal')
    for r,t in zip(extra['cases'],GUARDS):same((r['id'],r['entry'],r['provider'],r['hex'],r['inputs']),t,'additive stimulus');same([r['expected'][k] for k in ('ok','words','fault')],[False,[],None],'additive manual answer')
    same(extra['original_packet'],dict(revision='369ba76b7',path=BASE+'/cases.json',preserve_original_16=True),'additive origin');same(extra['domain_basis'],{k:original['domains'][k] for k in ('Count','Pos','Byte','Total')},'guard domains');same(set(original['providers'])&set(extra['providers']),{'values'},'provider collision');same(original['providers']['values']['source'],extra['providers']['values']['source'],'same values literal')
    same([r['id'] for r in packet['use_programs']],[name for name,_ in USES],'four U programs')
    for unit,(name,expected) in zip(packet['use_programs'],USES):
        same(len(unit['observations']),len(expected),'U cases')
        for r,t in zip(unit['observations'],expected):same((r['id'],r['hex'],r['inputs'],r['ok'],r['words']),t,'independent U literal');same(r['fault'],None,'no U Fault')
    same(packet['record_client_reuse']['source_revision'],'1a0c598f415562bb6f82100d0ca3b5431d5a2205','record materialization base')
    providers={**original['providers'],**{k:v for k,v in extra['providers'].items() if k!='values'}};same(list(providers),['values','fault-on-255','read-refuses','word-256','read-faults','size17','value7-to256'],'provider order');records=original['cases']+extra['cases'];same(len({r['id'] for r in records}),20,'distinct20')
    need(d['owned_outputs'][0].endswith('/providers/fault-on-255/calibration-O0.bin'),'planned first output');logical=d['owned_outputs'][0].rsplit('/providers/fault-on-255/',1)[0];maps=[(logical,a.artifacts.absolute())]
    for item in a.map:
        key,sep,value=item.partition('=');need(sep,'map logical=restored');maps.append((key,Path(value).absolute()))
    need(len({key for key,_ in maps})==len(maps),'duplicate map')
    for key,value in maps:need(type(key) is str and key.startswith('/') and str(PurePosixPath(key))==key and '..' not in PurePosixPath(key).parts and value.resolve()==value,'unsafe map')
    def physical(name):
        need(type(name) is str and name.startswith('/') and str(PurePosixPath(name))==name and '..' not in PurePosixPath(name).parts,'unsafe logical path');found=[(key,value) for key,value in maps if name==key or name.startswith(key+'/')];need(found,'missing explicit saved map: '+name);key,value=max(found,key=lambda x:len(x[0]));return value/name[len(key):].lstrip('/')
    def record(meta):
        need(type(meta['bytes']) is int and type(meta['blob']) is str and re.fullmatch('[0-9a-f]{40}',meta['blob']) and type(meta['identity']) is list and len(meta['identity'])==8 and all(type(v) is int for v in meta['identity']),'snapshot types');path=physical(meta['path']);value=raw(path);same((len(value),blob(value),stat.S_IMODE(path.stat().st_mode)),(meta['bytes'],meta['blob'],stat.S_IMODE(meta['identity'][5])),'saved bytes/blob/mode');return value
    need(a.report.resolve().is_relative_to(a.artifacts.resolve()),'report outside artifacts');inputs={r['path']:r for r in d['inputs']};same(len(inputs),len(d['inputs']),'unique protected paths')
    for r in d['inputs']:record(r)
    def named(relative):
        found=[r for name,r in inputs.items() if name.endswith('/'+relative)];same(len(found),1,'one protected '+relative);return found[0]
    producer=named(HERE+'/runtime.py');same(producer['blob'],a.producer_blob,'Root-selected producer');root=producer['path'][:-len('/'+HERE+'/runtime.py')];core=root+'/core';vive=core+'/.lake/build/bin/vive';query=core+'/.lake/build/bin/declarations';native=core+'/.lake/build/bin/nativeC'
    same(named(BASE+'/qualify.py')['blob'],QUALIFY_BLOB,'frozen pure-source producer helper')
    for relative,selected in ((HERE+'/cases.json',a.packet),(BASE+'/cases.json',a.original),(BASE+'/alternatives/guards.json',a.guards),(HERE+'/core-review.json',a.review)):same(record(named(relative)),raw(selected),'selected/protected association')
    expected_fixed=[(x,a.source_revision) for x in (HERE+'/runtime.py',BASE+'/qualify.py',RETIRE,REFERENCE,BASE+'/observer.c')]+[(HERE+'/cases.json',a.fixture_revision),(BASE+'/cases.json',d['oracle_revision']),(BASE+'/alternatives/guards.json',a.fixture_revision),(HERE+'/core-review.json',a.review_git),(BASE+'/program.vive',a.fixture_revision),(BASE+'/source-api.json',a.fixture_revision)]
    same(d['frozen_inputs'],[dict(path=path,revision=revision,blob=named(path)['blob']) for path,revision in expected_fixed],'complete frozen source/helper/oracle inventory')
    same(review['correspondence'],CORRESPONDENCE,'Root docs-only correspondence');same(d['build_approval'],dict(git=APPROVAL,path='surface/tests/context/focused-edits/facts/ordinary-build-approval.json',actual_build=BUILD,actual_core_tree=CORRESPONDENCE['build_core_tree'],review_git=a.review_git,review_path=HERE+'/core-review.json',review_blob=a.review_blob,correspondence=CORRESPONDENCE,fresh_build=False),'historical actual tools plus explicit docs review')
    same(d['final_tools'],d['tools'],'final tools');same(len(d['tools']),7,'three Core/four host tools')
    for i,(name,expected) in enumerate(TOOLS.items()):same(d['tools'][i]['path'],core+'/.lake/build/bin/'+name,'Core tool order');same((d['tools'][i]['bytes'],d['tools'][i]['blob']),expected,'exact approved Core ELF bytes')
    builds=[r for r in d['inputs'] if r['blob']==BUILD_BLOB];same(len(builds),1,'one byte-approved build report');build_raw=record(builds[0]);same(blob(build_raw),BUILD_BLOB,'fixed historical build bytes');build=json.loads(build_raw) # Only this exact Git-blob-bound receipt permits elapsed-time floats.
    same([build[k] for k in ('status','revision','core_tree')],['passed',BUILD,CORRESPONDENCE['build_core_tree']],'actual build');same([(r['path'],r['bytes'],r['blob'],r['identity']) for r in build['tool_artifacts']],[(r['path'],r['bytes'],r['blob'],r['identity'][:6]) for r in d['tools'][:3]],'historical build/tool records');lake=build['command'][0]
    same(d['child_environment'],dict(PATH=str(PurePosixPath(lake).parent)+':/usr/sbin:/usr/bin:/bin',HOME=d['child_environment']['HOME'],PYTHONDONTWRITEBYTECODE='1',ASAN_OPTIONS='detect_leaks=1',UBSAN_OPTIONS='halt_on_error=1',LC_ALL='C.UTF-8',TZ='UTC'),'explicit child environment');need(type(d['child_environment']['HOME']) is str and d['child_environment']['HOME'].startswith('/'),'HOME path')
    commands={r['label']:r for r in d['commands']};same(len(commands),len(d['commands']),'unique actors');used=[]
    def actor(label,argv,cwd=root,binary=False):
        need(label not in used,'duplicate expected actor');used.append(label);r=commands[label];same(r['argv'],argv,'exact argv: '+label);same(r['cwd'],cwd,'exact cwd');same(r['guard_kind'],'tracked-source-native-elf' if binary else 'full-source','actual guard kind');same([r['outcome'],r['returncode']],['completed',0],'completed zero actor');need('termination_failure' not in r,'unsettled actor')
        for stream in ('stdout','stderr'):same(r[stream]['path'],logical+'/streams/'+label+'/'+stream+'.bin','actor/stream association')
        value=record(r['stdout']);same(record(r['stderr']),b'','empty actor stderr');return value
    def snapshot(label,program,provider,words=None,scalars=0,helpers=0):
        value=actor(label+'-snapshot',[query,'--snapshot',program]);same(record(inputs[str(PurePosixPath(program).parent)+'/'+label+'-snapshot.json']),value,'snapshot/raw stdout association');paths=[program] if program==provider else [program,provider];same(decode(value),dict(version=1,entry=program,sources=[[name,raw(physical(name)).decode()] for name in paths],interface=interface(words,scalars,helpers)),'complete typed closure snapshot')
    refs=[];natives=[];outputs=[]
    def observe(label,program,entry,provider,rows,scalars,words,kind):
        directory=str(PurePosixPath(program).parent);tape=directory+'/'+label+'-inputs.json';same(decode(record(inputs[tape])),[dict(id=r['id'],bytes=list(bytes.fromhex(r['hex'])),inputs=r['inputs'],ok=r['expected']['ok'],words=r['expected']['words']) for r in rows],'manual Reference stimuli')
        value=decode(actor(label+'-Reference',[lake,'env','lean','--run',root+'/'+REFERENCE,program,entry,tape],core));sites=value['fault_sites'];fault_site={'source_procedure':'read_first','line':5 if kind=='fault-on-255' else 2} if kind in ('fault-on-255','read-faults') else None;same(len(sites),1 if fault_site else 0,'exact Fault inventory');expected=[]
        if sites:need(set(sites[0])=={'source_procedure','procedure','location'} and type(sites[0]['procedure']) is str and bool(sites[0]['procedure']),'Fault metadata');same((sites[0]['source_procedure'],sites[0]['location']),('read_first',provider+':'+str(fault_site['line'])),'exact provider Fault anchor')
        for row in rows:
            fault=row['expected']['fault'];message=None
            if fault:same(fault,fault_site,'manual Fault cause');message=sites[0]['location']+": fault in procedure '"+sites[0]['procedure']+"'"
            expected.append(dict(id=row['id'],ok=row['expected']['ok'],words=row['expected']['words'],fault=message,unchanged_memory=True,allocations=0))
        same(value,dict(cases=len(rows),fault_sites=sites,observations=expected),'Reference manual literals');refs.append(dict(label=label,actual=value))
        symbol={0:'vive_record_leaf',1:'vive_record_run',2:'vive_record_probe'}[scalars];export=actor(label+'-export',[native,'export',program,entry,symbol]);matches=list(re.finditer(rb'(?m)^bool '+symbol.encode()+rb'\(([^\n]*)\) \{\n',export));same(len(matches),1,'unique typed export');parts=[x.strip() for x in matches[0].group(1).split(b',')];shapes=[rb'const uint8_t \*\w+',rb'size_t \w+']+[rb'uint64_t \w+']*scalars+[rb'uint64_t \*\w+']*words;need(len(parts)==len(shapes) and all(re.fullmatch(x,y) for x,y in zip(shapes,parts)),'exact physical C arity')
        c=directory+'/'+label+'.c';same(record(inputs[c]),b'#define _GNU_SOURCE\n'+export+('\n#include "'+root+'/'+BASE+'/observer.c"\n').encode(),'same-TU C/observer')
        for mode,flags in MODES.items():
            binary=directory+'/'+label+'-'+mode+'.bin';actor(label+'-'+mode+'-build',[d['tools'][-1]['path'],'-std=c11',*flags,'-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types','-DRECORD_SCALARS='+str(scalars),'-DRECORD_OUTPUTS='+str(words),'-I',core+'/runtime',c,'-o',binary]);outputs.append(binary)
            for placement in ('left','right'):
                for row in rows:
                    actual=decode(actor(label+'-'+mode+'-'+placement+'-'+row['id'],[binary,'observe',row['hex'],*map(str,row['inputs']),placement],binary=True));same(actual,dict(ok=row['expected']['ok'],words=row['expected']['words'],trace=[]),'native literal');natives.append(dict(label=label,mode=mode,placement=placement,id=row['id'],actual=actual))
    paths={}
    for name,profile in providers.items():
        provider=logical+'/providers/'+name+'/provider.vive';same(record(inputs[provider]),profile['source'].encode(),'provider literal');paths[name]=provider;actor('provider-'+name+'-check',[vive,'check',provider]);snapshot('provider-'+name,provider,provider)
    leaf=dict(id='leaf-255',hex='ff',inputs=[],expected=dict(ok=False,words=[],fault=dict(source_procedure='read_first',line=5)));observe('calibration',paths['fault-on-255'],'read_first',paths['fault-on-255'],[leaf],0,1,'fault-on-255')
    python=commands['api-control-Reply']['argv'][0];need(type(python) is str and python.startswith('/'),'recorded absolute Python invocation');prefix=[python,'-B',root+'/surface/vive'];common=['--core-library',paths['values'],'--core-query','compiled','--lake',lake]
    for result in ('Reply','Field'):
        source=logical+'/sources/api-'+result+'.vive';same(record(inputs[source]),(packet['prefix']+'pub run(view input:Bytes,n:Count)->'+result+'{return Ok(0);}\n').encode(),'literal API control');same(decode(actor('api-control-'+result,prefix+['api',source]+common)),small_api(result),'independent complete U API control')
    jobs=[]
    for unit in packet['use_programs']:
        source=logical+'/sources/'+unit['id']+'.vive';same(record(inputs[source]),(packet['prefix']+unit['body']).encode(),'literal U source');rows=[dict(**row,expected={k:row[k] for k in ('ok','words','fault')}) for row in unit['observations']];jobs.append((unit['id'],source,'values','run',rows,1,2,2,small_api('Field' if unit['id']=='U04' else 'Reply'),4))
    text=record(named(BASE+'/program.vive')).decode()
    for edit in packet['record_client_reuse']['edits_each_exactly_once']:same(text.count(edit['old']),1,'exact frozen loop edit');text=text.replace(edit['old'],edit['new'])
    source=logical+'/sources/record-count.vive';same(record(inputs[source]),text.encode(),'exact counted record materialization');api=decode(record(named(BASE+'/source-api.json')))
    for name in providers:
        for entry in ('run','probe'):
            rows=[row for row in records if (row['provider'],row['entry'])==(name,entry)]
            if rows:jobs.append(('record-'+name+'-'+entry,source,name,entry,rows,1 if entry=='run' else 2,3,2 if entry=='run' else 1,api,6))
    same(len(jobs),12,'twelve Source units');emissions=[];treatments=[];selected_count=0
    for label,source,kind,entry,rows,scalars,words,helpers,api,functions in jobs:
        provider=paths[kind];common=['--core-library',provider,'--core-query','compiled','--lake',lake];same(decode(actor(label+'-Source-check',prefix+['check',source]+common)),dict(status='checked',profile='scalar-0-readonly-bytes',functions=functions,core_admission='not-run'),'full Source check');same(decode(actor(label+'-api',prefix+['api',source]+common)),api,'complete Source API');products=[]
        for style in ('inline','shared'):
            program=logical+'/products/'+label+'/'+style+'.vive';mapping=logical+'/products/'+label+'/'+style+'.map.json';part=label+'-'+style;actor(part+'-emit',prefix+['emit-core-export',source,'--entry',entry,'--calls',style,'--output',program,'--map',mapping]+common);record(inputs[program]);decode(record(inputs[mapping]));actor(part+'-Core-check',[vive,'check',program]);snapshot(part,program,provider,words,scalars,helpers);emissions.append(dict(unit=label,requested=style,product=inputs[program],mapping=inputs[mapping]));products.append((style,program))
        equal=record(inputs[products[0][1]])==record(inputs[products[1][1]]);selected=products[:1] if equal else products;treatments.append(dict(unit=label,requested=['inline','shared'],byte_equal=equal,executed=[style for style,_ in selected],cases=[row['id'] for row in rows]));selected_count+=len(selected)
        for style,program in selected:observe(label+'-'+style,program,'surface_export',provider,rows,scalars,words,kind)
    same(d['emissions'],emissions,'all24 admitted emitted products/maps');same(len(emissions),24,'24 emissions');same(d['treatments'],treatments,'exact byte-derived route coalescing');same(d['reference'],refs,'Reference ledger');same(d['native'],natives,'native ledger');expected=dict(reference=sum(row['actual']['cases'] for row in refs),native=len(natives),binaries=len(outputs));same(expected['native'],expected['reference']*6,'all modes/placements');same(expected['binaries'],3+3*selected_count,'all selected builds');same(d['expected'],expected,'derived expected cohort')
    all_equal=all(row['byte_equal'] for row in treatments)
    if all_equal:same(expected,dict(reference=28,native=168,binaries=39),'fully coalesced28/168/39')
    same(used,[row['label'] for row in d['commands']],'complete ordered actor plan');same(len(used),117+5*selected_count+expected['native'],'derived actor total');same([sum(row['guard_kind']=='full-source' for row in d['commands']),sum(row['guard_kind']=='tracked-source-native-elf' for row in d['commands'])],[117+5*selected_count,expected['native']],'actual guard counts');same(d['owned_outputs'],outputs,'exact owned output plan');same([r['path'] for r in d['built_outputs']],outputs,'all completed ELF snapshots');same(len(d['cleanup']),len(outputs),'all retirement rows')
    for built,retired in zip(d['built_outputs'],d['cleanup']):
        need(type(built['bytes']) is int and type(built['identity']) is list and len(built['identity'])==8 and all(type(v) is int for v in built['identity']) and built['identity'][2]==built['bytes']>0 and stat.S_ISREG(built['identity'][5]) and built['identity'][5]&0o111 and built['identity'][7]==1 and re.fullmatch('[0-9a-f]{40}',built['blob']),'persisted ELF identity');same(retired['path'],built['path'],'retirement order');same(retired['snapshot'],built,'exact built/retired identity');same([retired['completed'],retired['absent'],retired['consumers']],[True,True,[]],'completed retirement');need(type(retired['inspections']) is list and type(retired['allocated_bytes']) is int and retired['allocated_bytes']>=0 and not os.path.lexists(physical(built['path'])),'retirement/absence')
    same(d['retired_allocated_bytes'],sum(row['allocated_bytes'] for row in d['cleanup']),'allocated retirement ledger')
    print(json.dumps(dict(status='passed-saved-count-bytes-consistency',commands=len(used),all_routes_byte_equal=all_equal,Reference=expected['reference'],native=expected['native'],retired=len(outputs),host=0,limits='Saved consistency only. No targets, producer/compiler/helper imports, Git, live path fallback, execution authentication, current ELF/inode requirement, reconstructed historical processes, physical sentinel arrays, native proof or efficiency claim. Map semantics and protected source-to-Git correspondence beyond explicit caller selections remain recorded evidence.'),sort_keys=True))

if __name__=='__main__':main()
