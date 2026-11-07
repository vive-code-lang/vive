#!/usr/bin/env python3
"""UNRUN saved alternative consistency reader. No targets, Git, producer or compiler imports."""
import argparse, ast, hashlib, json, os, re, stat
from pathlib import Path, PurePosixPath

SOURCE='1a0c598f415562bb6f82100d0ca3b5431d5a2205'
BASELINE='7faebd77cf6c0bee2bb25ec147443a44bb59d9f7'
CORE_TREE='aadd25d10ead975422d681ae5c2f12dcfaaf6209'
HELPER_SHA256='3640312757f1b66be15afac21d0db11abd48fadf07e974e5d69b2e3c87fb86fe'
BUILD_REPORT_BLOB='e0fedba94e16c180c79aa40e4ba64581b2f1da64'
BASE_REPORT=(1177290,'063f0d6319f7e1803ca0b901a9cb7f6a12294f3c')
PLACEMENTS=('left','right')
PROVIDERS=('values','fault-on-255','read-refuses','word-256','read-faults','size17','value7-to256')
GUARDS=[('AG01','run','values','00000000000000000000',[5]),
 ('AG02','probe','values','000000000000000000000000000000000000',[17,17]),
 ('AG03','run','size17','0107',[1]),('AG04','run','value7-to256','0107',[1])]
BASE_FILES=[('jobs/Source-inline-values-run/Source-inline-values-run.c',20480,'344e679354785800c426f890e40fd735b278df96'),
 ('jobs/Source-inline-values-run/client-snapshot.json',8109,'0235abda58d0c222cfc72e64f822d01217523a17'),
 ('jobs/Source-inline-values-probe/Source-inline-values-probe.c',5282,'99e1b1a70a9f63ec1d6294e3ca9c3fe7af2812ab'),
 ('jobs/Source-inline-values-probe/client-snapshot.json',3763,'9ba83e94c5438f30a70c7e1d8a3dba0a0e303541'),
 ('jobs/Core-manual-values-run/Core-manual-values-run.c',8155,'06311f89a5ba6da352c64940c90159dd945ae568'),
 ('jobs/Core-manual-values-run/client-snapshot.json',5240,'25975d23d6601e7104c36139688e41ab6d02628f'),
 ('jobs/Core-manual-values-probe/Core-manual-values-probe.c',3856,'6377260651eda27b39bb056f27ec90f8b735254f'),
 ('jobs/Core-manual-values-probe/client-snapshot.json',5246,'c3188bf499376ffbdd19f9f99d0eb29480e994c5'),
 ('frozen/observer.c',8705,'af7f85fb3855725108dff0e1e55067f4037b1582')]
POLICY=dict(version=1,tracked_clean='before/after every actor',untracked_discovery='initial/final and before/after every non-native actor',native='tracked Git status, fixed HEAD, existing protected inputs/tools and exact completed owned ELF before/after',source_hold='coordination rule throughout; untracked discovery is sampled at source/tool boundaries, not native-only boundaries')

def helpers(path):
    """Select pure definitions from the externally fixed b301 reader, never its main."""
    fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW)
    with os.fdopen(fd,'rb') as stream:
        s=os.fstat(stream.fileno())
        if not stat.S_ISREG(s.st_mode) or s.st_size!=17753:raise ValueError('wrong baseline helper file')
        data=stream.read(17754)
    if hashlib.sha256(data).hexdigest()!=HELPER_SHA256:raise ValueError('wrong b301 baseline helper source')
    tree=ast.parse(data);functions={'need','same','blob','raw','decode','interface'}
    constants={'CASES_BLOB','APPROVAL','BUILD','TOOLS','MODES','FLAGS','TABLE'}
    selected=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in functions or isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in constants]
    names={n.name if isinstance(n,ast.FunctionDef) else n.targets[0].id for n in selected}
    if names!=functions|constants or len(selected)!=len(names):raise ValueError('wrong helper definitions')
    env=dict(hashlib=hashlib,json=json,os=os,re=re,stat=stat,Path=Path,PurePosixPath=PurePosixPath)
    exec(compile(ast.Module(body=selected,type_ignores=[]),str(path),'exec'),env)
    return env

def wrapper(data,entry):
    matches=list(re.finditer(rb'(?m)^bool vive_record_'+entry.encode()+rb'\(([^\n]*)\) \{\n',data))
    need(len(matches)==1,'unique public wrapper');m=matches[0];end=data.find(b'\n}\n',m.end());need(end>=0,'wrapper boundary')
    params=[x.strip() for x in m.group(1).split(b',')]
    shapes=[rb'const uint8_t \*\w+',rb'size_t \w+']+[rb'uint64_t \w+']*(1 if entry=='run' else 2)+[rb'uint64_t \*\w+']*3
    need(len(params)==len(shapes) and all(re.fullmatch(x,y) for x,y in zip(shapes,params)),'exact wrapper ABI')
    return data[m.start():end+3]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('report','artifacts','helper','cases','guards','approval','baseline-root'):p.add_argument('--'+name,type=Path,required=True)
    for name in ('guards-blob','approval-blob','producer-blob'):p.add_argument('--'+name,required=True)
    p.add_argument('--map',action='append',default=[]);a=p.parse_args()
    for name in ('guards_blob','approval_blob','producer_blob'):
        if not re.fullmatch('[0-9a-f]{40}',getattr(a,name)):raise ValueError('Root-selected full Git blob required: '+name)
    global need,same,blob,raw,decode,interface
    h=helpers(a.helper)
    for name in ('need','same','blob','raw','decode','interface'):globals()[name]=h[name]
    d=decode(raw(a.report));packet=decode(raw(a.cases));extra=decode(raw(a.guards));approval=decode(raw(a.approval))
    same(blob(raw(a.cases)),h['CASES_BLOB'],'wrong original369 oracle');same(blob(raw(a.guards)),a.guards_blob,'wrong frozen7a4 guard packet');same(blob(raw(a.approval)),a.approval_blob,'wrong Root-selected1a0 approval')
    same([d[k] for k in ('schema','cohort','status','source_revision','behavior_status','cleanup_complete','first_failure','model_requests')],['byte-record-alternatives-qualification/1','alternatives','passed-bounded-byte-record-alternatives',SOURCE,'passed',True,None,0],'not completed exact alternative producer')
    need('cleanup_failure' not in d and re.fullmatch('369ba76b7[0-9a-f]{31}',d['contract_revision']),'wrong contract/failure state');same(d['source_guard_policy'],POLICY,'actual phase guard policy')
    same(len(packet['cases']),16,'original16')
    for i,(row,t) in enumerate(zip(packet['cases'],h['TABLE']),1):
        same(row['id'],'B%02d'%i,'original id order');same((row['entry'],row['provider'],row['hex'],row['inputs'],row['expected']['ok'],row['expected']['words'],row['expected']['fault']),t,'manual original literal')
    same(extra['format'],'byte-record-additive-guards-v1','guard format');same(extra['original_packet'],dict(revision='369ba76b7',path='surface/authoring/bytes/record-filter/cases.json',preserve_original_16=True),'guard origin');same(extra['domain_basis'],{k:packet['domains'][k] for k in ('Count','Pos','Byte','Total')},'guard domains')
    same(len(extra['cases']),4,'four additive literals')
    for row,t in zip(extra['cases'],GUARDS):
        same((row['id'],row['entry'],row['provider'],row['hex'],row['inputs']),t,'manual additive stimulus');same([row['expected'][k] for k in ('ok','words','fault')],[False,[],None],'manual additive answer')
    same(set(packet['providers'])&set(extra['providers']),{'values'},'duplicate provider set');same(extra['providers']['values']['source'],packet['providers']['values']['source'],'unchanged values provider')
    providers={**packet['providers'],**{k:v for k,v in extra['providers'].items() if k!='values'}};same(list(providers),list(PROVIDERS),'exact provider order');rows20=packet['cases']+extra['cases'];same(len({r['id'] for r in rows20}),20,'distinct20')
    need(d['owned_outputs'][0].endswith('/calibration/calibration-O0.bin'),'planned first ELF');logical=d['owned_outputs'][0].rsplit('/calibration/',1)[0]
    mappings=[(logical,a.artifacts.absolute())]
    for item in a.map:
        key,sep,value=item.partition('=');need(sep,'map requires logical=restored');mappings.append((key,Path(value).absolute()))
    need(len({k for k,v in mappings})==len(mappings),'duplicate path map')
    for key,value in mappings:need(str(PurePosixPath(key))==key and key.startswith('/') and '..' not in PurePosixPath(key).parts and value.resolve()==value,'noncanonical map')
    def physical(name):
        need(type(name) is str and str(PurePosixPath(name))==name and name.startswith('/') and '..' not in PurePosixPath(name).parts,'unsafe logical path')
        found=[(k,v) for k,v in mappings if name==k or name.startswith(k+'/')];need(found,'missing explicit path map: '+name);k,v=max(found,key=lambda x:len(x[0]));return v/name[len(k):].lstrip('/')
    def record(meta):
        data=raw(physical(meta['path']));same((len(data),blob(data)),(meta['bytes'],meta['blob']),'saved bytes/blob');return data
    need(a.report.resolve().is_relative_to(a.artifacts.resolve()),'report outside restored root')
    inputs={r['path']:r for r in d['inputs']};same(len(inputs),len(d['inputs']),'unique protected inputs')
    for r in d['inputs']:record(r)
    def input_named(suffix):
        found=[r for path,r in inputs.items() if path.endswith(suffix)];same(len(found),1,'one protected '+suffix);return found[0]
    same(record(input_named('/record-filter/cases.json')),raw(a.cases),'protected frozen original');same(record(input_named('/alternatives/guards.json')),raw(a.guards),'protected guards');same(record(input_named('/alternatives/baseline-approval.json')),raw(a.approval),'protected external approval');same(input_named('/record-filter/qualify.py')['blob'],a.producer_blob,'Root-selected producer bytes')
    same(d['additive_packet'],dict(path=input_named('/alternatives/guards.json')['path'],blob=a.guards_blob),'additive source association')
    same(d['final_tools'],d['tools'],'final historical tool ledger');same(len(d['tools']),7,'three Core/four host tools');same(d['build_approval']['revision'],h['APPROVAL'],'e4 external build approval');same(d['build_approval']['build_revision'],h['BUILD'],'actual ab2 build')
    for name,t in h['TOOLS'].items():
        found=[r for r in d['tools'] if r['path'].endswith('/core/.lake/build/bin/'+name)];same(len(found),1,'required Core tool');same((found[0]['bytes'],found[0]['blob']),t,'actual approved ELF object')
    build_rows=[r for r in d['inputs'] if r['blob']==BUILD_REPORT_BLOB];same(len(build_rows),1,'exact approved build report');build=decode(record(build_rows[0]));same([build[k] for k in ('status','revision','core_tree')],['passed',h['BUILD'],CORE_TREE],'coherent actual build')
    same([(r['path'],r['bytes'],r['blob'],r['identity']) for r in build['tool_artifacts']],[(r['path'],r['bytes'],r['blob'],r['identity'][:6]) for r in d['tools'][:3]],'historical build/tool correspondence')
    core=d['tools'][0]['path'].rsplit('/.lake/build/bin/vive',1)[0];root=core.rsplit('/core',1)[0];here=root+'/surface/authoring/bytes/record-filter';alt=here+'/alternatives';lake=build['command'][0]
    same(d['child_environment'],dict(PATH=str(PurePosixPath(lake).parent)+':/usr/sbin:/usr/bin:/bin',PYTHONDONTWRITEBYTECODE='1',ASAN_OPTIONS='detect_leaks=1',UBSAN_OPTIONS='halt_on_error=1',LC_ALL='C.UTF-8',TZ='UTC',HOME=d['child_environment']['HOME']),'recorded explicit child environment');need(type(d['child_environment']['HOME']) is str and d['child_environment']['HOME'].startswith('/'),'recorded HOME path')
    same([approval[k] for k in ('schema','source_revision','Core_tree')],['byte-record-baseline-approval/1',BASELINE,CORE_TREE],'Root baseline approval');same((approval['report']['bytes'],approval['report']['blob']),BASE_REPORT,'fixed baseline report');same([(r['relative'],r['bytes'],r['blob']) for r in approval['files']],BASE_FILES,'exact nine-file baseline inventory')
    base_raw=raw(a.baseline_root/'report.json');same((len(base_raw),blob(base_raw)),BASE_REPORT,'approved relocated baseline');base=decode(base_raw)
    same([base[k] for k in ('status','source_revision','behavior_status','cleanup_complete','first_failure')],['passed-bounded-byte-record-qualification',BASELINE,'passed',True,None],'completed historical baseline');same(base['final_tools'],base['tools'],'baseline final tools');same([(r['path'],r['bytes'],r['blob']) for r in base['tools']],[(r['path'],r['bytes'],r['blob']) for r in d['tools']],'all seven actual baseline/alternative tool objects')
    same(base['build_approval'],d['build_approval'],'unchanged build approval');same([len(base['native']),sum(r['actual']['cases'] for r in base['reference']),len(base['built_outputs']),len(base['cleanup'])],[294,49,57,57],'baseline matrix')
    files={}
    for relative,size,digest in BASE_FILES:
        data=raw(a.baseline_root/relative);same((len(data),blob(data)),(size,digest),'approved baseline inventory bytes');files[relative]=data
    same(record(input_named('/record-filter/observer.c')),files['frozen/observer.c'],'unchanged qualified observer')
    # Every byte in the approved copied view also belonged to this producer's protected inputs.
    base_input=[r for r in d['inputs'] if r['blob']==BASE_REPORT[1] and r['bytes']==BASE_REPORT[0]];same(len(base_input),1,'protected baseline report');base_logical=base_input[0]['path'].rsplit('/report.json',1)[0]
    same(record(base_input[0]),base_raw,'protected relocated baseline report')
    for relative,size,digest in BASE_FILES:same(record(inputs[base_logical+'/'+relative]),files[relative],'protected baseline inventory association')
    expected_host=[]
    for entry in ('run','probe'):
        for mode in h['MODES']:
            for placement in PLACEMENTS:
                for case in ('null-input','null-out-0','null-out-1','null-out-2','input-overlap-0','input-overlap-1','input-overlap-2','alias-0-1','alias-0-2','alias-1-2'):
                    expected_host.append(dict(label='Source-inline-values-'+entry,mode=mode,actual=dict(kind='host',case=case,placement=placement,baseline_ok=True,baseline_words=[1,1,7] if entry=='run' else [0,2,0],ok=False,unchanged_outputs=True,unchanged_input=True)))
    same(base['host'],expected_host,'exact120 historical Source-only host observations');same(d['host'],[],'zero fresh host observations')
    same(d['baseline_prerequisite'],dict(approval_pin=SOURCE,approval_path='surface/authoring/bytes/record-filter/alternatives/baseline-approval.json',approval_blob=a.approval_blob,source_revision=BASELINE,report=approval['report'],qualified_host_observations=120,host_scope='Source-inline values run/probe only; Core malformed-host coverage is not claimed',fresh_host_observations=0),'exact explicit reuse scope')
    commands={r['label']:r for r in d['commands']};same(len(commands),len(d['commands']),'unique actors');used=[]
    def actor(label,argv,cwd=root,native=False):
        used.append(label);r=commands[label];same(r['argv'],argv,'actual actor argv: '+label);same(r['cwd'],cwd,'actual cwd');same(r['guard_kind'],'tracked-source-native-elf' if native else 'full-source','actual guard kind');same([r['outcome'],r['returncode']],['completed',0],'completed zero actor')
        for stream in ('stdout','stderr'):same(r[stream]['path'],logical+'/streams/'+label+'/'+stream+'.bin','stream/actor association')
        value=record(r['stdout']);same(record(r['stderr']),b'','empty actor stderr');return value
    def snapshot(label,target,provider,language,entry,path):
        data=actor(label,[core+'/.lake/build/bin/declarations','--snapshot',target]);same(raw(physical(path)),data,'saved snapshot equals exact stdout');paths=[target] if target==provider else [target,provider]
        same(decode(data),dict(version=1,entry=target,sources=[[x,raw(physical(x)).decode('utf-8')] for x in paths],interface=interface(language,entry)),'complete source closure/typed snapshot')
    leaf=dict(id='leaf-255',hex='ff',inputs=[],expected=dict(ok=False,words=[],fault=dict(source_procedure='read_first',line=5)))
    groups=[('calibration','read_first','fault-on-255',[leaf])]
    for language,route in (('Source','pattern-coalesced'),('Core','lean')):
        for provider in PROVIDERS:
            for entry in ('run','probe'):
                rows=[r for r in rows20 if (r['provider'],r['entry'])==(provider,entry)]
                if rows:groups.append((language+'-'+route+'-'+provider+'-'+entry,entry,provider,rows))
    refs=[];natives=[];outputs=[];coalesced=[];reuse=[];metadata=[];python=None
    for label,entry,kind,rows in groups:
        directory=logical+'/calibration' if label=='calibration' else logical+'/jobs/'+label;provider=directory+'/provider.vive';program=provider if label=='calibration' else directory+'/client.vive';selected=entry
        same(record(inputs[provider]),providers[kind]['source'].encode(),'exact provider literal');actor(label+'-provider-check',[core+'/.lake/build/bin/vive','check',provider])
        if label!='calibration':
            snapshot(label+'-provider-snapshot',provider,provider,'provider',entry,directory+'/provider-snapshot.json')
            if label.startswith('Source-'):
                chosen=commands[label+'-Source-check']['argv'][0]
                if python is None:python=chosen
                need(type(python) is str and python.startswith('/'),'absolute Python invocation');same(chosen,python,'one recorded Python invocation alias')
                prefix=[python,'-B',root+'/surface/vive'];common=['--core-library',provider,'--core-query','compiled','--lake',lake]
                same(decode(actor(label+'-Source-check',prefix+['check',alt+'/pattern.vive']+common)),dict(status='checked',profile='scalar-0-readonly-bytes',functions=6,core_admission='not-run'),'full Source check')
                same(decode(actor(label+'-api',prefix+['api',alt+'/pattern.vive']+common)),decode(record(input_named('/record-filter/source-api.json'))),'complete Source API')
                emitted=[]
                for requested in ('inline','shared'):
                    target=directory+'/client-'+requested+'.vive';mapping=directory+'/map-'+requested+'.json';part=label+'-'+requested
                    actor(part+'-emit',prefix+['emit-core-export',alt+'/pattern.vive','--entry',entry,'--calls',requested,'--output',target,'--map',mapping]+common);record(inputs[mapping]);decode(record(inputs[mapping]));record(inputs[target]);emitted.append(inputs[target])
                    actor(part+'-Core-check',[core+'/.lake/build/bin/vive','check',target]);snapshot(part+'-Core-snapshot',target,provider,'Source',entry,directory+'/client-'+requested+'-snapshot.json')
                same(record(emitted[0]),record(emitted[1]),'exact emitted Source bytes/coalescing');coalesced.append(dict(label=label,emissions=emitted,executed='inline',runtime_treatments=1));program=directory+'/client-inline.vive';selected='surface_export'
            else:
                same(record(inputs[program]),record(input_named('/alternatives/lean-core.vive')),'exact optimized Core source');actor(label+'-Core-check',[core+'/.lake/build/bin/vive','check',program]);snapshot(label+'-Core-snapshot',program,provider,'Core',entry,directory+'/client-snapshot.json')
        stimulus=directory+'/'+label+'-inputs.json';same(decode(record(inputs[stimulus])),[dict(id=r['id'],bytes=list(bytes.fromhex(r['hex'])),inputs=r['inputs'],ok=r['expected']['ok'],words=r['expected']['words']) for r in rows],'literal Reference stimulus')
        actual=decode(actor(label+'-Reference',[lake,'env','lean','--run',root+'/surface/tests/libraries/borrowed-bytes/syntax/PositionReference.lean',program,selected,stimulus],core));expected=[]
        for row in rows:
            fault=row['expected']['fault'];message=None
            if fault:
                sites=[x for x in actual['fault_sites'] if x['source_procedure']==fault['source_procedure'] and x['location']==provider+':'+str(fault['line'])];same(len(sites),1,'exact provider Fault255/B16 anchor');message=sites[0]['location']+": fault in procedure '"+sites[0]['procedure']+"'"
            expected.append(dict(id=row['id'],ok=row['expected']['ok'],words=row['expected']['words'],fault=message,unchanged_memory=True,allocations=0))
        same(actual,dict(cases=len(rows),fault_sites=actual['fault_sites'],observations=expected),'complete Reference literals');refs.append(dict(label=label,actual=actual))
        width=0 if label=='calibration' else 1 if entry=='run' else 2;symbol=('vive_record_leaf','vive_record_run','vive_record_probe')[width]
        exported=actor(label+'-export',[core+'/.lake/build/bin/nativeC','export',program,selected,symbol]);cfile=directory+'/'+label+'.c';same(record(inputs[cfile]),b'#define _GNU_SOURCE\n'+exported+('\n#include "'+here+'/observer.c"\n').encode(),'same-TU typed observer/export')
        if kind=='values':
            language='Source' if label.startswith('Source-') else 'Core';oldlabel=language+('-inline-' if language=='Source' else '-manual-')+'values-'+entry;oldprefix='jobs/'+oldlabel+'/'
            old=wrapper(files[oldprefix+oldlabel+'.c'],entry);fresh=wrapper(exported,entry);row=dict(language=language,entry=entry,bytes=len(fresh),blob=blob(fresh),equal_to_baseline=fresh==old)
            oldsnapshot=decode(files[oldprefix+'client-snapshot.json']);need(set(oldsnapshot)=={'version','entry','sources','interface'},'complete historical snapshot');same(oldsnapshot['version'],1,'historical snapshot version');same(oldsnapshot['interface'],interface(language,entry),'complete historical interface')
            if language=='Source':need(fresh==old,'Source host wrapper reuse bytes differ');reuse.append(row)
            else:row['scope']='ABI metadata comparison only; no Core malformed-host coverage';metadata.append(row)
        for mode in h['MODES']:
            binary=directory+'/'+label+'-'+mode+'.bin';actor(label+'-'+mode+'-build',[d['tools'][-1]['path'],'-std=c11',*h['FLAGS'][mode],'-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types','-DRECORD_SCALARS='+str(width),'-I',core+'/runtime',cfile,'-o',binary]);outputs.append(binary)
            for placement in PLACEMENTS:
                for row in rows:
                    value=decode(actor(label+'-'+mode+'-'+placement+'-'+row['id'],[binary,'observe',row['hex'],*map(str,row['inputs']),placement],native=True));same(value,dict(ok=row['expected']['ok'],words=row['expected']['words'],trace=[]),'native literal');natives.append(dict(label=label,mode=mode,placement=placement,id=row['id'],actual=value))
    same(used,[r['label'] for r in d['commands']],'exact ordered444 actor plan');same(len(used),444,'444 commands');same(d['reference'],refs,'Reference ledger');same(d['native'],natives,'native ledger');same([sum(x['actual']['cases'] for x in refs),len(natives),len(outputs)],[41,246,51],'complete matrix');same(d['coalesced_routes'],coalesced,'eight coalesced emissions');same(len(coalesced),8,'eight Source groups');same(d['host_wrapper_reuse'],reuse,'two Source-only wrapper witnesses');same(d['Core_wrapper_metadata'],metadata,'two Core metadata-only witnesses')
    same([sum(r['guard_kind']=='tracked-source-native-elf' for r in d['commands']),sum(r['guard_kind']=='full-source' for r in d['commands'])],[246,198],'actual guard treatment totals');same(d['owned_outputs'],outputs,'owned51 output plan');same([r['path'] for r in d['built_outputs']],outputs,'51 built ELF identities');same(len(d['cleanup']),51,'51 retired outputs');same(d['native_binaries'],51,'binary count')
    for built,retired in zip(d['built_outputs'],d['cleanup']):
        need(type(built['identity']) is list and len(built['identity'])==8 and all(type(x) is int for x in built['identity']) and type(built['bytes']) is int and built['identity'][2]==built['bytes']>0 and stat.S_ISREG(built['identity'][5]) and built['identity'][5]&0o111 and built['identity'][7]==1 and re.fullmatch('[0-9a-f]{40}',built['blob']),'persisted ELF identity')
        same(retired['path'],built['path'],'retirement order');same(retired['snapshot'],built,'exact completed/retired snapshot');same([retired['completed'],retired['absent'],retired['consumers']],[True,True,[]],'retirement completed');need(type(retired['allocated_bytes']) is int and retired['allocated_bytes']>=0 and not os.path.lexists(physical(built['path'])),'retired binary present/invalid allocation')
    same(d['retired_allocated_bytes'],sum(r['allocated_bytes'] for r in d['cleanup']),'allocation ledger');same([r['path'] for r in d['retirement_inspections']],outputs,'51 retirement inspection associations');need(all(type(r['fallbacks']) is list for r in d['retirement_inspections']),'retirement inspection records')
    print(json.dumps(dict(status='passed-saved-byte-record-alternatives-consistency',commands=444,Reference=41,native=246,retired=51,fresh_host=0,historical_Source_host=120,limits='Saved consistency only: no runtime replay, execution authentication, historical inode reconstruction, continuous source seal, independent physical sentinel reconstruction or Core malformed-host claim. Maps and Fault-site tables remain recorded metadata; Python invocation alias correspondence is not independently reconstructed.'),sort_keys=True))

if __name__=='__main__':main()
