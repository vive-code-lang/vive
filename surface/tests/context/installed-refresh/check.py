"""UNRUN draft: primary22 plus eleven frozen ordinary installed-refresh controls."""
import argparse
import base64
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import types
sys.dont_write_bytecode=True

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'AGENTS.md').is_file() and (p/'surface/vive').is_file())
HERE='surface/tests/context/installed-refresh/'
CONTRACT='a36bd7337cf504500730355e71ad0d234a2e6f88'
PRODUCER='9d512f819433c0e798ecc391c69c4c21acd275db'
APPROVAL='63601a853ed65ed45521d780369a0ae8f788be77'
POLICY='038dd560018f7e9de02fd916b67bdc5c11ac9179'
OLD='e53031890cf3d1091eb92e395b5bd0a898a0a84b'
BRIDGE='surface/tests/context/captured-bridge/'
INPUTS=ROOT/'.local/object-model-research/captured-query-real-normal-01/inputs'


def require(value,message):
    if not value:raise RuntimeError(message)


def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def canonical(value):return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode()
def same(a,b,message):
    if type(a) is bytes or type(b) is bytes:require(type(a) is bytes and type(b) is bytes and a==b,message)
    else:require(canonical(a)==canonical(b),message)
def write(path,value):path.write_bytes(json.dumps(value,sort_keys=True,indent=2,ensure_ascii=False,allow_nan=False).encode()+b'\n')
def git(*args):
    p=subprocess.run(['git',*args],cwd=ROOT,capture_output=True,timeout=60,check=True)
    require(not p.stderr,'Git source read wrote stderr');return p.stdout
def regular(path):
    info=path.lstat();require(path.resolve(strict=True)==path and stat.S_ISREG(info.st_mode),'redirected/nonregular input')
    return [info.st_dev,info.st_ino,info.st_size,info.st_mtime_ns,stat.S_IMODE(info.st_mode)]
def decode(raw):
    def pairs(rows):
        value={}
        for key,item in rows:require(key not in value,'duplicate JSON key');value[key]=item
        return value
    def refuse(_):raise RuntimeError('reply is outside integer finite JSON profile')
    return json.loads(raw.decode('utf-8'),object_pairs_hook=pairs,parse_float=refuse,parse_constant=refuse)


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--source-revision',required=True);parser.add_argument('--output',type=Path,required=True);args=parser.parse_args()
    out=args.output.absolute();require(out.resolve()==out and not out.exists(),'use a fresh canonical output directory');out.mkdir(mode=0o700)
    report=dict(status='running',source_revision=args.source_revision,producer_revision=PRODUCER,approval_revision=APPROVAL,contract_revision=CONTRACT,
        python_optimize=sys.flags.optimize,argv=sys.argv,actors=[],helper_objects=[],first_failure=None,
        limits='Primary original22 plus eleven frozen ordinary controls only. No FIFO/pyc/member-fault/framing gate, builds, provider operations or client execution. Historical540 query/build correspondence and launcher/Python/stdlib remain trusted; no public basis/edit or token/native theorem.')
    watched={};current='setup'
    def save():write(out/'report.json',report)
    def guard():
        require(git('rev-parse','HEAD').decode().strip()==args.source_revision,'HEAD changed')
        require(not git('status','--porcelain','--untracked-files=normal'),'producing checkout is dirty')
        for path,(raw,info) in watched.items():same(regular(path),info,'bound input identity changed');same(path.read_bytes(),raw,'bound input bytes changed')
    def retain(path,raw):
        require(not path.exists(),'refuse retained evidence overwrite');path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw);watched[path]=(raw,regular(path));return path
    def source(pin,path):
        raw=git('show',pin+':'+path);retain(out/'used-source'/pin/path,raw);report['helper_objects'].append(dict(git=pin,path=path,blob=blob(raw),bytes=len(raw)));return raw
    def load(name,pin,path):
        require(name not in sys.modules,'helper module already loaded');module=types.ModuleType(name);module.__file__=str(ROOT/path);sys.modules[name]=module
        exec(compile(source(pin,path),'git:'+pin+':'+path,'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__);return module
    save()
    try:
        require(Path(__file__).resolve()==ROOT/HERE/'check.py','promote and commit reviewed runner first')
        require(re.fullmatch('[0-9a-f]{40}',args.source_revision) is not None,'use full producing revision');guard()
        source(args.source_revision,HERE+'check.py')
        recipe=load('_installed_refresh_recipe',PRODUCER,HERE+'installation.py')
        require(recipe.APPROVAL_GIT==APPROVAL and recipe.APPROVAL_PATH==HERE+'approval.json','producer selects another external approval')
        # Temporary conventional helper names satisfy their original imports; all
        # executed bytes come from exact Git objects, never checkout pyc files.
        names=('installation','integrity','check');sentinel=object();previous={n:sys.modules.get(n,sentinel) for n in names}
        try:
            for name in names:sys.modules.pop(name,None)
            load('installation',OLD,BRIDGE+'installation.py');integrity=load('integrity',OLD,BRIDGE+'integrity.py');old=load('check',OLD,BRIDGE+'check.py')
        finally:
            for name,value in previous.items():
                if value is sentinel:sys.modules.pop(name,None)
                else:sys.modules[name]=value
        process=load('_installed_refresh_process',args.source_revision,'surface/tests/cross_layer/processes.py')
        packet_raw=git('show',CONTRACT+':'+HERE+'cases.json');packet=decode(packet_raw);retain(out/'cases.json',packet_raw)
        inputs=packet['literal_inputs'];oracles={}
        for name,key in [('source','source_oracle'),('bridge','bridge_oracle')]:
            row=inputs[key];raw=git('show',row['git']+':'+row['path']);same(blob(raw),row['blob'],'frozen oracle differs');retain(out/(name+'-oracle.json'),raw);oracles[name]=decode(raw)
        oracle,bridge=oracles['source'],oracles['bridge'];states={s['id']:s for s in bridge['source_oracle']['expected_states']}
        same(list(states),packet['positive_cohort']['states'],'original eleven states changed');literal=oracle['fixtures']['client.vive'];same(len(literal),53,'Source53 changed')
        approval,expected_profile,approval_raw=recipe.approved(ROOT)
        same(approval_raw,git('show',APPROVAL+':'+HERE+'approval.json'),'wrong external approval bytes')
        same((approval['contract_revision'],approval['profile_name'],approval['compiler_revision'],approval['member_count'],approval['source_bytes']),
            (CONTRACT,packet['new_profile']['name'],packet['new_profile']['compiler_git'],38,369899),'external profile/byte inventory differs')
        policy=next(r for r in approval['members'] if r['module']=='surface.tools.profile_data')
        same((policy['git'],policy['blob'],policy['bytes']),(POLICY,'652994a34ccfc0418ad14597cd3e68e6591f5fc0',4254),'new policy not separately frozen')
        installed,metadata=recipe.capture(ROOT,out)
        profile=decode((installed/'profile.json').read_bytes());bundle=decode((installed/'bundle.json').read_bytes())
        recipe.verify_offered_profile(ROOT,profile);same(profile,expected_profile,'offered profile differs from independent external approval')
        rows={r['module']:r for r in approval['members']};same(len(rows),38,'duplicate approval member')
        same([r['module'] for r in bundle['members']],[r['module'] for r in approval['members']],'bundle member order/inventory differs')
        for row in bundle['members']:
            raw=base64.b64decode(row['source_b64'],validate=True);same((blob(raw),len(raw)),(rows[row['module']]['blob'],rows[row['module']]['bytes']),'offered member differs from external object')
        same((metadata['installation'],metadata['source_bytes'],metadata['compiler_revision']),
             (blob(recipe.canonical(expected_profile)),approval['source_bytes'],approval['compiler_revision']),'producer manifest differs')
        same(metadata,dict(profile_name=approval['profile_name'],installation=blob(recipe.canonical(expected_profile)),
            approval_git=APPROVAL,approval_path=HERE+'approval.json',approval_blob=blob(approval_raw),compiler_revision=approval['compiler_revision'],
            bootstrap_blob=approval['bootstrap']['blob'],member_count=38,source_bytes=approval['source_bytes'],members=approval['members']),'complete producer metadata differs')
        for path in installed.iterdir():watched[path]=(path.read_bytes(),regular(path))
        report['installation']=metadata;report['profile_bytes']=len((installed/'profile.json').read_bytes());report['bundle_bytes']=len((installed/'bundle.json').read_bytes())
        report['bundle_blob']=blob((installed/'bundle.json').read_bytes())
        artifact,record=(INPUTS/name for name in ('declarations.elf','build-record.json'));a=inputs['artifact']
        for path,want,size in [(artifact,a['blob'],a['bytes']),(record,a['build_record_blob'],None)]:
            info=regular(path);raw=path.read_bytes();same(blob(raw),want,'wrong approved native input');require(size is None or len(raw)==size,'wrong artifact size');watched[path]=(raw,info)
        retain(out/'build-record.json',watched[record][0]);report['native_input']=dict(artifact=str(artifact),artifact_blob=a['blob'],artifact_bytes=a['bytes'],record_blob=a['build_record_blob'],copied_artifact=False)
        providers={}
        for kind in ('ordinary','retained'):
            row=inputs[kind];raw=git('show',inputs['providers_git']+':'+row['path']);same(blob(raw),row['blob'],'actual Reader provider differs')
            providers[kind]=retain(out/'providers'/(kind+'.vive'),raw)
        vectors=next(r for r in packet['source_schema_profile_controls'] if r['id']=='R3-profile')
        vector=ROOT/vectors['provider_path'];raw=git('show',vectors['provider_git']+':'+vectors['provider_path'])
        same(blob(raw),vectors['provider_blob'],'actual vector provider object differs')
        same(vector.read_bytes(),raw,'actual vector provider bytes differ');watched[vector]=(raw,regular(vector));providers['vector']=vector
        retain(out/'providers/vector-root.vive',raw)
        candidate_raw=git('show',vectors['source_git']+':'+vectors['source_path']);same(blob(candidate_raw),vectors['source_blob'],'R3 candidate differs');retain(out/'vector-candidate.vive',candidate_raw)
        r3row=next(r for r in packet['source_schema_profile_controls'] if r['id']=='R3-R09-raw-marker')
        r3raw=git('show',r3row['source_git']+':'+r3row['cases_path']);same(blob(r3raw),r3row['cases_blob'],'R3 exclusion packet changed');retain(out/'R3-cases.json',r3raw)
        r09=next(r for r in decode(r3raw)['refused'] if r['id']=='R09-marker-with-explicit-family');marker=candidate_raw.decode()
        for edit in r09['edits']:same(marker.count(edit['old']),1,'R3 marker edit ambiguous');marker=marker.replace(edit['old'],edit['new'],1)
        marker=(marker+r09['append_function']).encode()
        planned=[]
        for kind in packet['positive_cohort']['providers']:
            for ident in packet['positive_cohort']['states']:
                state=states[ident];planned.append((kind+'-'+ident,kind,('\n'.join(literal)+'\n').encode(),old.selection(oracle,state['select']),{},dict(status='collected-internal-captured-bridge'),state))
        for row in packet['source_schema_profile_controls']:
            text=list(literal);selected=old.selection(oracle,states[row.get('state','A02')]['select']);kind=row.get('provider','ordinary');extra={}
            if row['id'] in ('R3-profile','R3-R09-raw-marker'):
                raw=candidate_raw if row['id']=='R3-profile' else marker;selected=deepcopy(vectors['selection']);kind='vector'
            elif row['id']=='G01':
                item=oracle['ambiguous_origin'][0];s=item['select'];text=[*literal[:10],*item['tail_lines']]
                selected=dict(function=s['function_ordinal'],function_span=s['function_name_span'],statement=s['statement'],head_span=s['head_span']);raw=('\n'.join(text)+'\n').encode()
            else:
                edit=row.get('source_edit',{})
                if 'insert_before_line' in edit:text.insert(edit['insert_before_line']-1,edit['text'])
                elif 'replace_line' in edit:text[edit['replace_line']-1]=edit['text']
                elif 'replace_all' in edit:text=[line.replace(*edit['replace_all']) for line in text]
                if 'selection' in row:selected=old.selection(oracle,row['selection'])
                selected.update(row.get('selection_override',{}));extra=deepcopy(row.get('request_extra',{}))
                if 'limits' in row:extra['limits']=deepcopy(row['limits'])
                raw=('\n'.join(text)+'\n').encode()
            planned.append((row['id'],kind,raw,selected,extra,row['expect'],None))
        same(len(planned),33,'changed primary/control inventory');require(len({r[0] for r in planned})==33,'duplicate actor label');report['plan']=[r[0] for r in planned];save()
        def expected_descriptor(request,kind):
            result=integrity.expected_dependencies(request,metadata,bundle,retained=kind=='retained')
            # Only the capture projection changes. All remaining literal fields
            # are independently computed by the untouched old receiver helper.
            result['capture']=dict(installation=blob(recipe.canonical(expected_profile)),compiler_revision=approval['compiler_revision'],
                member_count=approval['member_count'],source_bytes=approval['source_bytes'],objects=sorted([[r['module'],r['blob']] for r in approval['members']]))
            return result
        outer_keys=sorted(packet['output_schemas']['success_outer']['keys']);members=set(rows)
        for label,kind,raw,selected,extra,expected,state in planned:
            current=label;guard();directory=out/label;directory.mkdir();source_path=retain(directory/'client.vive',raw)
            request=dict(schema='internal-captured-bridge-request/1',source=str(source_path),provider=str(providers[kind]),artifact=str(artifact),build_record=str(record),selection=deepcopy(selected),**extra)
            write(directory/'request.json',request);watched[directory/'request.json']=((directory/'request.json').read_bytes(),regular(directory/'request.json'))
            argv=[sys.executable,'-I','-S','-B',*(['-O'] if sys.flags.optimize else []),str(installed/'captured_loader.py'),str(installed/'profile.json'),str(installed/'bundle.json'),str(directory/'request.json')]
            actor=dict(label=label,argv=argv,cwd=str(ROOT),environment=dict(LC_ALL='C',TZ='UTC'),outcome='attempted',expected=expected)
            report['actors'].append(actor);write(directory/'process.json',actor);save()
            try:p=process.run_process(argv,cwd=ROOT,timeout=600,env=actor['environment'])
            except BaseException as error:
                for key in ('stdout','stderr'):
                    value=getattr(error,key,None) or b'';(directory/(key+'.bin')).write_bytes(value.encode() if type(value) is str else value)
                actor.update(outcome=type(error).__name__);write(directory/'process.json',actor);save();raise
            stdout,stderr=p.stdout.encode(),p.stderr.encode();(directory/'stdout.bin').write_bytes(stdout);(directory/'stderr.bin').write_bytes(stderr)
            actor.update(outcome='completed',returncode=p.returncode,stdout_bytes=len(stdout));write(directory/'process.json',actor);save()
            require(p.returncode==0 and not stderr and stdout.endswith(b'\n') and stdout.count(b'\n')==1 and len(stdout)<=16384,'unexpected outer refusal/process/frame failure')
            reply=decode(stdout);same(sorted(reply),outer_keys,'outer fields omitted/added');same((reply['status'],reply['installation'],reply['configured_members']),('ok',metadata['installation'],38),'wrong actual approved installation')
            loaded=reply['loaded_members'];require(type(loaded) is list and all(type(n) is str and n in members for n in loaded),'unknown loaded member');same(loaded,sorted(set(loaded)),'duplicate/reordered loaded inventory')
            runtime=reply['runtime'];same(sorted(runtime),sorted(['implementation','version','isolated','no_site','dont_write_bytecode','optimize','flags','xoptions','import_paths','warnoptions','filesystem_encoding']),'runtime descriptor incomplete')
            same([runtime[k] for k in ('implementation','version','isolated','no_site','dont_write_bytecode','optimize')],[sys.implementation.name,list(sys.version_info[:3]),1,1,1,sys.flags.optimize],'wrong isolated worker runtime')
            same([runtime['flags'][k] for k in ('isolated','no_site','no_user_site','dont_write_bytecode','ignore_environment','safe_path','optimize')],[1,1,1,1,1,True,sys.flags.optimize],'wrong runtime flags')
            same((runtime['xoptions'],runtime['warnoptions']),({},[]),'unrequested Python startup options');require(type(runtime['import_paths']) is list and all(type(p) is str and Path(p).is_absolute() for p in runtime['import_paths']),'nonisolated import paths')
            result=reply['result'];same(result['status'],expected['status'],'wrong frozen status/category');same(result['core_admission'],'not-run','provider query became client admission')
            if state is not None:
                same(sorted(result),sorted(packet['output_schemas']['success_inner']['keys']),'success payload incomplete')
                same((result['query_admission'],result['public_basis']),('checked-provider-observations',False),'invented authority')
                old.verify_facts(result['facts'],state,oracle,str(source_path));integrity.verify_dependencies(result['dependencies'],expected_descriptor(request,kind))
            elif result['status']=='source-rejected':
                same(sorted(result),sorted(packet['output_schemas']['source_failure_inner']['keys']),'Source failure leaked/omitted fields');d=result['diagnostic']
                require({'code','message','line','column'}<=set(d)<={'code','message','line','column','source'},'Diagnostic.record shape changed');same(d['code'],expected['code'],'wrong normal Source diagnostic')
                require(type(d['message']) is str and all(type(d[k]) is int and d[k]>0 for k in ('line','column')),'diagnostic location/message missing')
            else:same(result,dict(status='unavailable',reason=expected['reason'],core_admission='not-run'),'refusal changed or leaked facts/dependencies')
            guard();actor['validated']=True;save()
        same((len(report['actors']),sum(a['label'].startswith(('ordinary-A','retained-A')) for a in report['actors'])),(33,22),'incomplete primary cohort')
        report.update(status='passed-installed-refresh-primary22-and-eleven-ordinary-controls',positive_requests=22,positive_checked_queries_worker_reported=44,
            unsupported_vector='Normal Graph.check precedes profile refusal in unchanged worker; no vector facts or independent phase/process observer.',special_controls='not-run; FIFO/pyc/member faults/framing remain separate')
        guard();save()
    except BaseException as error:
        report.update(status='failed',first_failure=dict(stage=current,type=type(error).__name__,message=str(error)));save();raise


if __name__=='__main__':main()
