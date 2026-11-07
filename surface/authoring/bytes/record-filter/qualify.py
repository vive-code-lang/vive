"""Bounded independent byte-record Source/Core behavior qualification."""
import argparse
import hashlib
import json
import os
import re
import signal
from pathlib import Path
import stat
import subprocess
import sys

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE=ROOT/'surface/authoring/bytes/record-filter'
CORE=ROOT/'core'
REFERENCE=ROOT/'surface/tests/libraries/borrowed-bytes/syntax/PositionReference.lean'
FREEZE='369ba76b7'
BUILD_APPROVAL='e4d45d7ebb4b3acfb9e98a5c4489e60598555f0e'
BUILD_PATH='surface/tests/context/focused-edits/facts/ordinary-build-approval.json'
BASELINE_SOURCE='7faebd77cf6c0bee2bb25ec147443a44bb59d9f7'
ALT=HERE/'alternatives'
MODES={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
def need(v,m):
    if not v:raise ValueError(m)
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def identity(path):
    s=path.lstat();return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode,s.st_uid,s.st_nlink]
def snap(path):
    a=identity(path);raw=path.read_bytes();need(a==identity(path),'snapshot changed');return dict(path=str(path),identity=a,bytes=len(raw),blob=blob(raw))
def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT,timeout=60)
def write(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as stream:stream.write(raw)
RETIREMENT=ROOT/'surface/tests/resources/count-iteration/runtime.py'
def consumers(path,inspections):
    # Reuse the qualified same-UID executable/cmdline scanner. Execute its exact
    # source directly: no cached bytecode or package initializer substitution.
    namespace={'__file__':str(RETIREMENT),'__name__':'_byte_record_retirement_helper'}
    exec(compile(RETIREMENT.read_bytes(),str(RETIREMENT),'exec'),namespace)
    return namespace['active_consumers'](path,inspections)

def formal(name,kind,entry=True,err=True,value=False):
    d=dict(name=name,ty=dict(kind=kind),entry=entry,ok=True,err=err,loanFrom=None)
    if value:d['valueInput']=True
    return d
def proc(name,formals):return dict(name=name,params=[],orderParams=[],keyParams=[],formals=formals)
def check_snapshot(actual,program,provider,language,entry):
    sources=[[str(program),program.read_text()]]
    if program!=provider:sources.append([str(provider),provider.read_text()])
    need(set(actual)=={'version','entry','sources','interface'} and actual['version']==1 and actual['entry']==str(program) and actual['sources']==sources,'complete source closure differs')
    providers=[proc(n,[formal('input','bytes'),formal('value','word',False,False)]) for n in ('read_first','read_size')]
    if language=='provider':expected=providers
    elif language=='Core':
        expected=[proc(n,[formal('input','bytes'),*[formal(p,'word',value=True) for p in (['records'] if n=='run' else ['first','last'])],*[formal(p,'word',False,False) for p in ('tag','count','total')]]) for n in ('run','probe')]+providers
    else:
        n=1 if entry=='run' else 2
        expected=[proc('surface_export',[formal('v3','bytes'),*[formal('v'+str(4+i),'word') for i in range(n)],*[formal('v'+str(i),'word',False,False) for i in range(3)]])]
        expected += [proc('surface_fn_'+str(i),[formal('v2','bytes'),formal('v0','word'),formal('v1','word')]) for i in range(1,3 if entry=='run' else 2)]
        expected+=providers
    need(actual['interface']==dict(procedures=expected,nominals=[]),'complete typed procedure interface differs')

def public_wrapper(raw,entry):
    """Exact fixed exporter framing; never normalize worker calls or guards."""
    symbol=('vive_record_'+entry).encode();found=list(re.finditer(rb'(?m)^bool '+symbol+rb'\(([^\n]*)\) \{\n',raw))
    need(len(found)==1,'missing unique public C wrapper');match=found[0];end=raw.find(b'\n}\n',match.end())
    need(end>=0,'unexpected generated wrapper framing')
    params=[p.strip() for p in match.group(1).split(b',')]
    shapes=[rb'const uint8_t \*\w+',rb'size_t \w+']+[rb'uint64_t \w+']*(1 if entry=='run' else 2)+[rb'uint64_t \*\w+']*3
    need(len(params)==len(shapes) and all(re.fullmatch(shape,value) for shape,value in zip(shapes,params)),'wrong public wrapper signature')
    return raw[match.start():end+3]

def alternative_inputs(args,pin,protect,report):
    """Root-owned approval and literal inputs; no targets or inferred approval."""
    for name in ('pattern.vive','lean-core.vive','guards.json','baseline-approval.json'):
        path=ALT/name;need(path.resolve()==path and stat.S_ISREG(path.lstat().st_mode) and path.read_bytes()==git('show',pin+':'+path.relative_to(ROOT).as_posix()),'alternative input not fixed at producing pin');protect(path)
    extra=json.loads((ALT/'guards.json').read_bytes());approval=json.loads((ALT/'baseline-approval.json').read_bytes())
    need(extra['format']=='byte-record-additive-guards-v1' and [r['id'] for r in extra['cases']]==['AG01','AG02','AG03','AG04'],'not the four fixed additive cases')
    need(approval['schema']=='byte-record-baseline-approval/1' and approval['source_revision']==BASELINE_SOURCE and approval['Core_tree']=='aadd25d10ead975422d681ae5c2f12dcfaaf6209','wrong external baseline approval')
    root=args.baseline_root
    need(root is not None and root.is_absolute() and root.resolve()==root and stat.S_ISDIR(root.lstat().st_mode) and root.lstat().st_uid==os.getuid(),'explicit canonical owned baseline root required')
    path=root/'report.json';need(path.resolve()==path and stat.S_ISREG(path.lstat().st_mode),'unsafe baseline report');protect(path);data=path.read_bytes();need(set(approval['report'])=={'bytes','blob'} and [len(data),blob(data)]==[approval['report']['bytes'],approval['report']['blob']],'baseline report differs from Root approval');base=json.loads(data)
    need([base[k] for k in ('status','source_revision','behavior_status','cleanup_complete','first_failure')]==['passed-bounded-byte-record-qualification',BASELINE_SOURCE,'passed',True,None],'baseline not completed')
    need(base['final_tools']==base['tools'] and base['build_approval']['revision']==BUILD_APPROVAL and base['build_approval']['build_revision']==report['build_approval']['build_revision'],'baseline tool/build binding differs')
    need([(r['path'],r['bytes'],r['blob']) for r in base['tools']]==[(r['path'],r['bytes'],r['blob']) for r in report['tools']],'observer toolchain differs from qualified baseline')
    files={}
    for row in approval['files']:
        relative=row['relative'];need(type(relative) is str and relative and relative==Path(relative).as_posix() and relative!='.' and not relative.startswith('/') and '..' not in relative.split('/') and relative not in files and set(row)=={'relative','bytes','blob'},'bad baseline inventory')
        path=root/relative;need(path.resolve()==path and stat.S_ISREG(path.lstat().st_mode),'unsafe baseline inventory file');protect(path);data=path.read_bytes();need([len(data),blob(data)]==[row['bytes'],row['blob']],'approved baseline bytes differ');files[relative]=data
    need(files['frozen/observer.c']==(HERE/'observer.c').read_bytes(),'observer changed since baseline')
    expected_host=[];host_cases=['null-input','null-out-0','null-out-1','null-out-2','input-overlap-0','input-overlap-1','input-overlap-2','alias-0-1','alias-0-2','alias-1-2']
    for entry in ('run','probe'):
        for mode in MODES:
            for placement in ('left','right'):
                for case in host_cases:expected_host.append(dict(label='Source-inline-values-'+entry,mode=mode,actual=dict(kind='host',case=case,placement=placement,baseline_ok=True,baseline_words=[1,1,7] if entry=='run' else [0,2,0],ok=False,unchanged_outputs=True,unchanged_input=True)))
    need(base['host']==expected_host and len(base['native'])==294 and sum(x['actual']['cases'] for x in base['reference'])==49 and len(base['built_outputs'])==len(base['cleanup'])==57,'incomplete qualified baseline matrix')
    wrappers={}
    for language,route in (('Source','inline'),('Core','manual')):
        for entry in ('run','probe'):
            label=language+'-'+route+'-values-'+entry;prefix='jobs/'+label+'/'
            wrappers[language,entry]=public_wrapper(files[prefix+label+'.c'],entry)
            snapshot=json.loads(files[prefix+'client-snapshot.json']);need(set(snapshot)=={'version','entry','sources','interface'} and snapshot['version']==1,'baseline snapshot missing complete envelope')
    report['baseline_prerequisite']=dict(approval_pin=pin,approval_path=(ALT/'baseline-approval.json').relative_to(ROOT).as_posix(),approval_blob=blob((ALT/'baseline-approval.json').read_bytes()),source_revision=BASELINE_SOURCE,report=approval['report'],qualified_host_observations=120,host_scope='Source-inline values run/probe only; Core malformed-host coverage is not claimed',fresh_host_observations=0)
    report['coalesced_routes']=[];report['host_wrapper_reuse']=[];report['Core_wrapper_metadata']=[]
    return extra,wrappers

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-revision',required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--build-report',type=Path,required=True)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--cohort',choices=('baseline','alternatives'),default='baseline')
    parser.add_argument('--baseline-root',type=Path)
    args=parser.parse_args();args.lake=args.lake.absolute();args.build_report=args.build_report.absolute();pin=git('rev-parse',args.source_revision).decode().strip()
    out=args.artifacts.absolute();need(out.resolve()==out and out.is_relative_to(ROOT/'.local') and not out.exists(),'fresh owned output required');out.mkdir(mode=0o700)
    report=dict(schema='byte-record-qualification/1',status='running',source_revision=pin,contract_revision=git('rev-parse',FREEZE).decode().strip(),commands=[],inputs=[],tools=[],reference=[],native=[],host=[],cleanup=[],first_failure=None,model_requests=0,limits='16 informed independent manual histories; two requested Source routes share checked-frame lowering, plus independent handwritten Core. Pure-provider calls are manual obligations, not observed traces. Native Boolean ABI cannot classify Fault vs SourceTrap. No static parity, whole-agent, deployment, performance or native-proof claim.')
    protected={};tools={};binaries=[];owned_paths=[]
    report['source_guard_policy']=dict(version=1,tracked_clean='before/after every actor',untracked_discovery='initial/final and before/after every non-native actor',native='tracked Git status, fixed HEAD, existing protected inputs/tools and exact completed owned ELF before/after',source_hold='coordination rule throughout; untracked discovery is sampled at source/tool boundaries, not native-only boundaries')
    alternatives=args.cohort=='alternatives';expected_counts=(41,246,0,51) if alternatives else (49,294,120,57);baseline_wrappers=None
    if alternatives:report.update(schema='byte-record-alternatives-qualification/1',cohort='alternatives',limits='Original16 plus four separately frozen informed guards; new pattern Source and optimized Core. Two emitted Source routes must byte-match and execute once. Source host observations are qualified baseline reuse only after exact wrapper/tool/observer checks; Core malformed-host coverage is not claimed. No new Source profile/default, static parity, token ratio or native theorem.')
    def save():
        p=out/'report.next.json';p.write_text(json.dumps(report,indent=2)+'\n');p.replace(out/'report.json')
    def protect(path):
        row=snap(path);protected[path]=row;report['inputs'].append(row);save()
    def guard(native_binary=None):
        untracked='normal' if native_binary is None else 'no'
        need(git('rev-parse','HEAD').decode().strip()==pin and git('status','--porcelain','--untracked-files='+untracked)==b'','HEAD, tracked source or sampled untracked state changed')
        if native_binary is not None:
            p=native_binary;completed=[r for r in binaries if r['path']==str(p)]
            need(len(completed)==1 and p.is_absolute() and p.resolve()==p and p.is_relative_to(out),'native actor is not an exact completed owned path')
            s=p.lstat()
            need(stat.S_ISREG(s.st_mode) and s.st_uid==os.getuid() and s.st_nlink==1 and os.access(p,os.X_OK),'unsafe native actor ELF')
            need(snap(p)==completed[0],'completed native actor ELF changed')
        for p,r in protected.items():need(snap(p)==r,'protected input changed '+str(p))
        for p,s in tools.items():need(identity(p)==s,'actual tool changed '+str(p))
    env={'PATH':str(args.lake.absolute().parent)+':/usr/sbin:/usr/bin:/bin','PYTHONDONTWRITEBYTECODE':'1','ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1','LC_ALL':'C.UTF-8','TZ':'UTC','HOME':os.environ['HOME']}
    report['child_environment']=env
    def run(label,argv,cwd=ROOT,code=0,*,native_binary=None):
        if native_binary is not None:
            need(cwd==ROOT and code==0 and len(argv)>1 and str(argv[0])==str(native_binary) and argv[1] in ('observe','host'),'invalid native-only actor selection')
        guard(native_binary);directory=out/'streams'/label;directory.mkdir(parents=True);row=dict(label=label,argv=list(map(str,argv)),cwd=str(cwd),outcome='attempted',guard_kind='full-source' if native_binary is None else 'tracked-source-native-elf');report['commands'].append(row);save()
        with (directory/'stdout.bin').open('xb') as stdout,(directory/'stderr.bin').open('xb') as stderr:
            process=subprocess.Popen(row['argv'],cwd=cwd,env=env,stdout=stdout,stderr=stderr,start_new_session=True)
            row['pid']=process.pid;save()
            try:rc=process.wait(timeout=180)
            except BaseException as error:
                try:os.killpg(process.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                try:process.wait(timeout=15)
                except subprocess.TimeoutExpired:row['termination_failure']='process group did not settle within15s; retain live outputs'
                row.update(outcome='timeout' if isinstance(error,subprocess.TimeoutExpired) else 'interrupted',returncode=process.returncode)
                for k in ('stdout','stderr'):row[k]=snap(directory/(k+'.bin'))
                save();raise
        row.update(outcome='completed',returncode=rc)
        for k in ('stdout','stderr'):row[k]=snap(directory/(k+'.bin'))
        save();raw=(directory/'stdout.bin').read_bytes();err=(directory/'stderr.bin').read_bytes()
        guard(native_binary)
        need(rc==code and (err==b'' if code==0 else True),label+' failed: '+err.decode(errors='replace')[-1500:]);return raw
    def reference(label,program,entry,rows,provider):
        path=program.parent/(label+'-inputs.json');write(path,(json.dumps([dict(id=r['id'],bytes=list(bytes.fromhex(r['hex'])),inputs=r['inputs'],ok=r['expected']['ok'],words=r['expected']['words']) for r in rows])+'\n').encode());protect(path)
        actual=json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',REFERENCE,program,entry,path],CORE));need(actual['cases']==len(rows),'missing Reference rows');sites=actual['fault_sites'];expected=[]
        for row in rows:
            fault=row['expected']['fault'];message=None
            if fault:
                matches=[s for s in sites if s['source_procedure']==fault['source_procedure'] and s['location']==str(provider)+':'+str(fault['line'])]
                need(len(matches)==1,'missing exact provider fault anchor');message=matches[0]['location']+": fault in procedure '"+matches[0]['procedure']+"'"
            expected.append(dict(id=row['id'],ok=row['expected']['ok'],words=row['expected']['words'],fault=message,unchanged_memory=True,allocations=0))
        need(actual==dict(cases=len(rows),fault_sites=sites,observations=expected),'Reference mismatch '+label)
        report['reference'].append(dict(label=label,actual=actual));save()
    def native(label,program,entry,rows,inputs,provider,language=None,kind=None):
        symbol={0:'vive_record_leaf',1:'vive_record_run',2:'vive_record_probe'}[inputs]
        raw=run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',program,entry,symbol]);c=program.parent/(label+'.c');write(c,b'#define _GNU_SOURCE\n'+raw+('\n#include \"'+str(HERE/'observer.c')+'\"\n').encode());protect(c)
        if alternatives and kind=='values':
            logical_entry={1:'run',2:'probe'}[inputs]
            wrapper=public_wrapper(raw,logical_entry);row=dict(language=language,entry=logical_entry,bytes=len(wrapper),blob=blob(wrapper),equal_to_baseline=wrapper==baseline_wrappers[language,logical_entry])
            if language=='Source':need(row['equal_to_baseline'],'fresh Source wrapper differs; replan Source host gate');report['host_wrapper_reuse'].append(row)
            else:row['scope']='ABI metadata comparison only; no Core malformed-host coverage';report['Core_wrapper_metadata'].append(row)
            save()
        for mode,flags in MODES.items():
            binary=program.parent/(label+'-'+mode+'.bin')
            need(not binary.exists(),'owned binary already exists');owned_paths.append(binary);report.setdefault('owned_outputs',[]).append(str(binary));save()
            run(label+'-'+mode+'-build',[Path('/usr/sbin/clang').resolve(),'-std=c11',*flags,'-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types','-DRECORD_SCALARS='+str(inputs),'-I',CORE/'runtime',c,'-o',binary]);need(binary.read_bytes().startswith(b'\x7fELF'),'completed native output is not ELF');binaries.append(snap(binary));report['built_outputs']=binaries;save()
            for placement in ('left','right'):
                for row in rows:
                    actual=json.loads(run(label+'-'+mode+'-'+placement+'-'+row['id'],[binary,'observe',row['hex'],*row['inputs'],placement],native_binary=binary));need(actual==dict(ok=row['expected']['ok'],words=row['expected']['words'],trace=[]),'native mismatch '+label+'/'+row['id']);report['native'].append(dict(label=label,mode=mode,placement=placement,id=row['id'],actual=actual));save()
            if not alternatives and label.startswith('Source-inline-values-'):
                host=json.loads((HERE/'host-cases.json').read_bytes());adoption=json.loads((HERE/'host-adoption.json').read_bytes());need(adoption['omit']==['misaligned-out-0','misaligned-out-1','misaligned-out-2'] and adoption['host_observations']==120,'wrong explicit host correction')
                entry_name='run' if inputs==1 else 'probe'
                for placement in ('left','right'):
                    for case in (c for c in host['cases'] if c not in adoption['omit']):
                        actual=json.loads(run(label+'-'+mode+'-host-'+placement+'-'+case,[binary,'host',case,placement],native_binary=binary))
                        expected=dict(kind='host',case=case,placement=placement,baseline_ok=True,baseline_words=host['baseline_words'][entry_name],ok=False,unchanged_outputs=True,unchanged_input=True)
                        need(actual==expected,'host boundary mismatch')
                        report['host'].append(dict(label=label,mode=mode,actual=actual));save()

    def retire():
        completed={r['path']:r for r in binaries}
        for p in owned_paths:
            if not p.exists():
                report['cleanup'].append(dict(path=str(p),absent=True,never_completed=True));save();continue
            row=snap(p);expected=completed.get(str(p))
            need((expected is None or row==expected) and p.is_relative_to(out) and p.lstat().st_uid==os.getuid() and stat.S_ISREG(p.lstat().st_mode) and p.lstat().st_nlink==1,'retirement identity')
            inspections=[];used=consumers(p,inspections);report.setdefault('retirement_inspections',[]).append(dict(path=str(p),fallbacks=inspections));need(not used,'output still active');s=p.stat();need(snap(p)==row,'retirement output changed');p.unlink();report['cleanup'].append(dict(path=str(p),snapshot=row,completed=expected is not None,consumers=used,allocated_bytes=s.st_blocks*512,absent=not p.exists()));save()

    try:
        save();guard();approval_raw=git('show',BUILD_APPROVAL+':'+BUILD_PATH);approval=json.loads(approval_raw)['build'];build_raw=args.build_report.read_bytes();build=json.loads(build_raw)
        need(blob(build_raw)==approval['report_blob'] and build['status']=='passed' and build['revision']==approval['revision'] and build['core_tree']==approval['core_tree'] and git('rev-parse',pin+':core').decode().strip()==approval['core_tree'],'unapproved actual build')
        need(build['tool_artifacts']==approval['tool_artifacts'] and {r['path'] for r in build['tool_artifacts']}=={str(CORE/'.lake/build/bin'/n) for n in ('vive','declarations','nativeC')},'not the exact three approved Core tools')
        need(str(args.lake.absolute())==approval['command'][0],'Lake differs from approved actual toolchain')
        report['build_approval']=dict(revision=BUILD_APPROVAL,path=BUILD_PATH,blob=blob(approval_raw),build_revision=build['revision']);protect(args.build_report)
        for row in build['tool_artifacts']:
            p=Path(row['path']);s=snap(p);need(s['bytes']==row['bytes'] and s['blob']==row['blob'] and s['identity'][:6]==row['identity'],'tool bytes/identity differ');tools[p]=identity(p);report['tools'].append(s)
        for p in (Path(sys.executable).resolve(),args.lake.resolve(),args.lake.with_name('lean').resolve(),Path('/usr/sbin/clang').resolve()):
            tools[p]=identity(p);report['tools'].append(snap(p))
        producer=HERE/'qualify.py';need(Path(__file__).resolve()==producer and git('show',pin+':'+producer.relative_to(ROOT).as_posix())==producer.read_bytes(),'producer not at selected Git source');protect(producer)
        protect(REFERENCE);protect(RETIREMENT);need(git('show',pin+':'+RETIREMENT.relative_to(ROOT).as_posix())==RETIREMENT.read_bytes(),'retirement helper differs');contract=json.loads((HERE/'cases.json').read_bytes());need(git('show',FREEZE+':surface/authoring/bytes/record-filter/cases.json')==(HERE/'cases.json').read_bytes(),'oracle changed');need(len(contract['cases'])==16,'wrong cohort')
        for name in ('cases.json','program.vive','manual.vive','observer.c','host-cases.json','host-adoption.json','source-api.json'):protect(HERE/name)
        if alternatives:
            extra,baseline_wrappers=alternative_inputs(args,pin,protect,report)
            need(extra['original_packet']==dict(revision='369ba76b7',path='surface/authoring/bytes/record-filter/cases.json',preserve_original_16=True) and extra['domain_basis']=={k:contract['domains'][k] for k in ('Count','Pos','Byte','Total')},'additive origin/domain contract changed')
            need(set(contract['providers'])&set(extra['providers'])=={'values'} and contract['providers']['values']['source']==extra['providers']['values']['source'],'duplicate values provider differs')
            contract={**contract,'providers':{**contract['providers'],**{k:v for k,v in extra['providers'].items() if k!='values'}},'cases':[*contract['cases'],*extra['cases']]}
            need(len(contract['cases'])==len({r['id'] for r in contract['cases']})==20,'wrong merged20 cases');report['additive_packet']=dict(path=str(ALT/'guards.json'),blob=blob((ALT/'guards.json').read_bytes()))
        # Calibrate the causal provider before the skipped-value client witness.
        d=out/'calibration';provider=d/'provider.vive';write(provider,contract['providers']['fault-on-255']['source'].encode());protect(provider);run('calibration-provider-check',[CORE/'.lake/build/bin/vive','check',provider])
        calibration=[dict(id='leaf-255',hex='ff',inputs=[],expected=dict(ok=False,words=[],fault=dict(source_procedure='read_first',line=5)))]
        reference('calibration',provider,'read_first',calibration,provider);native('calibration',provider,'read_first',calibration,0,provider)
        for language,route in ((('Source','pattern-coalesced'),('Core','lean')) if alternatives else (('Source','inline'),('Source','shared'),('Core','manual'))):
            for kind in contract['providers']:
                for entry in contract['entries']:
                    rows=[r for r in contract['cases'] if (r['provider'],r['entry'])==(kind,entry)]
                    if not rows:continue
                    label=language+'-'+route+'-'+kind+'-'+entry;d=out/'jobs'/label;provider=d/'provider.vive';write(provider,contract['providers'][kind]['source'].encode());protect(provider);run(label+'-provider-check',[CORE/'.lake/build/bin/vive','check',provider]);snapshot=run(label+'-provider-snapshot',[CORE/'.lake/build/bin/declarations','--snapshot',provider]);write(d/'provider-snapshot.json',snapshot);check_snapshot(json.loads(snapshot),provider,provider,'provider',entry)
                    program=d/'client.vive'
                    if language=='Source':
                        source=ALT/'pattern.vive' if alternatives else HERE/'program.vive';common=['--core-library',provider,'--core-query','compiled','--lake',args.lake];prefix=[sys.executable,'-B',ROOT/'surface/vive']
                        checked=json.loads(run(label+'-Source-check',[*prefix,'check',source,*common]));need(checked['status']=='checked' and checked['profile']=='scalar-0-readonly-bytes' and checked['core_admission']=='not-run','unexpected Source check')
                        api=json.loads(run(label+'-api',[*prefix,'api',source,*common]));need(api==json.loads((HERE/'source-api.json').read_bytes()),'complete Source API mismatch')
                        if alternatives:
                            emissions=[]
                            for requested in ('inline','shared'):
                                emitted=d/('client-'+requested+'.vive');mapping=d/('map-'+requested+'.json');part=label+'-'+requested
                                run(part+'-emit',[*prefix,'emit-core-export',source,'--entry',entry,'--calls',requested,'--output',emitted,'--map',mapping,*common]);protect(emitted);protect(mapping)
                                run(part+'-Core-check',[CORE/'.lake/build/bin/vive','check',emitted]);snapshot=run(part+'-Core-snapshot',[CORE/'.lake/build/bin/declarations','--snapshot',emitted]);write(d/('client-'+requested+'-snapshot.json'),snapshot);check_snapshot(json.loads(snapshot),emitted,provider,language,entry);emissions.append(snap(emitted))
                            need((d/'client-inline.vive').read_bytes()==(d/'client-shared.vive').read_bytes(),'requested Source routes differ; replan distinct executions')
                            report['coalesced_routes'].append(dict(label=label,emissions=emissions,executed='inline',runtime_treatments=1));program=d/'client-inline.vive';save()
                        else:run(label+'-emit',[*prefix,'emit-core-export',source,'--entry',entry,'--calls',route,'--output',program,'--map',d/'map.json',*common]);protect(d/'map.json')
                        selected='surface_export'
                    else:write(program,((ALT/'lean-core.vive') if alternatives else (HERE/'manual.vive')).read_bytes());selected=entry
                    if not(alternatives and language=='Source'):
                        protect(program);run(label+'-Core-check',[CORE/'.lake/build/bin/vive','check',program]);snapshot=run(label+'-Core-snapshot',[CORE/'.lake/build/bin/declarations','--snapshot',program]);write(d/'client-snapshot.json',snapshot);check_snapshot(json.loads(snapshot),program,provider,language,entry)
                    reference(label,program,selected,rows,provider);native(label,program,selected,rows,len(contract['entries'][entry]['word_inputs']),provider,language,kind)
        need((sum(r['actual']['cases'] for r in report['reference']),len(report['native']),len(report['host']),len(binaries))==expected_counts,'incomplete behavior matrix')
        if alternatives:need(len(report['coalesced_routes'])==8 and len(report['host_wrapper_reuse'])==len(report['Core_wrapper_metadata'])==2,'incomplete route/Source-host reuse evidence')
        guard()
        report['final_tools']=[snap(Path(r['path'])) for r in report['tools']];need(report['final_tools']==report['tools'],'final actual tool bytes changed');report['behavior_status']='passed';save()
    except BaseException as error:
        report.update(status='failed-byte-record-alternatives' if alternatives else 'failed-byte-record-qualification',first_failure=dict(type=type(error).__name__,message=str(error)));save();raise
    finally:
        active_failure=sys.exc_info()[0] is not None
        try:
            retire();report['cleanup_complete']=True
            if not active_failure:need(len(report['cleanup'])==expected_counts[3] and all(r.get('completed') and r['absent'] and not Path(r['path']).exists() for r in report['cleanup']),'incomplete retirement')
        except BaseException as error:
            report['cleanup_failure']=dict(type=type(error).__name__,message=str(error))
            if not active_failure:
                report['status']='failed-byte-record-alternative-cleanup' if alternatives else 'failed-byte-record-cleanup';report['first_failure']=report['cleanup_failure'];raise
        finally:save()
    report.update(status='passed-bounded-byte-record-alternatives' if alternatives else 'passed-bounded-byte-record-qualification',native_binaries=len(binaries),retired_allocated_bytes=sum(r.get('allocated_bytes',0) for r in report['cleanup']));save();print(report['status']);return 0

if __name__=='__main__':raise SystemExit(main())
