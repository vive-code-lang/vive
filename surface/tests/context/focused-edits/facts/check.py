#!/usr/bin/env python3
"""Internal six-transaction facts/edit qualifier; promote/approve before running."""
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

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE = 'surface/tests/context/focused-edits/facts/'
PUBLIC = HERE+'check.py'
CONTRACT = '6cd9775ee003a8562bd4220b3c06a4284ab65fff'
FACTS = 'b10c8283c99bcb169a96b2d6ada0830b2fb67a27'
INSTALLATION = 'a57801d2cec8831db44bc567f965162e8f57142f'
APPROVAL = '63601a853ed65ed45521d780369a0ae8f788be77'
PRESENTER = 'd0e8b2ae5a714f2f6d75d3985a842d0ca9dc5699'
STORE = '7e179e0dfdd5ab9f8fab12a3b0ca132c2285cf20'
REAL = 'surface/tests/context/focused-delivery/'
BRIDGE = 'surface/tests/context/captured-bridge/'
REFRESH = 'surface/tests/context/installed-refresh/'
HELPERS = [
    ('_facts_editor', '9a2c55b5521ae3dae9521ac679112e9b575ba330',
     'surface/tests/context/focused-edits/editor.py', '2f15387e1462010c8287b1f5a0a4390e4d04f9cb'),
    ('_facts_recipe', '9d512f819433c0e798ecc391c69c4c21acd275db',
     REFRESH+'installation.py', 'c19b20325e177cc27f5d18b14091d72db56a34dd'),
    ('installation', 'e53031890cf3d1091eb92e395b5bd0a898a0a84b',
     BRIDGE+'installation.py', 'acf3529cd917c72879995d9fe8833c22206d101e'),
    ('integrity', 'e53031890cf3d1091eb92e395b5bd0a898a0a84b',
     BRIDGE+'integrity.py', 'ed923f92c103f19643a0d3a0dd351e00a614a499'),
    ('_facts_process', '27800c1e6745f940e8da5b67ea48c8da7ce5cefa',
     'surface/tests/cross_layer/processes.py', '068764492394d721521cdf14211d2a74af07c828')]
LIMITS = ('Twelve informed internal observations around six actual good ordinary body edits. '
    'Root-selected audited runtime/editor/REAL prerequisites are trusted host approvals; no replay. '
    'Ordinary CLI/checkout, loader/Python/stdlib, historical query/build correspondence and filesystem remain trusted. '
    'Observation-before, atomic body edit and observation-after are separate operations. '
    'No public basis/edit authority, native replay/theorem, static parity or task/cost claim.')


def need(value, message):
    if not value: raise ValueError(message)


def same(a, b, message):
    def equal(x,y):
        if type(x) is not type(y): return False
        if type(x) is dict: return x.keys()==y.keys() and all(equal(x[k],y[k]) for k in x)
        if type(x) in (list,tuple): return len(x)==len(y) and all(equal(v,w) for v,w in zip(x,y))
        return x==y
    need(equal(a,b),message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def canonical(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode()


def decode(raw):
    def pairs(rows):
        value={}
        for key,item in rows: need(key not in value,'duplicate JSON key');value[key]=item
        return value
    def bad(_): raise ValueError('noninteger/nonfinite JSON')
    return json.loads(raw,object_pairs_hook=pairs,parse_float=bad,parse_constant=bad)


def identity(path):
    need(path.resolve(strict=True)==path,'noncanonical input')
    s=path.lstat();need(stat.S_ISREG(s.st_mode),'nonregular input')
    return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode,s.st_uid,s.st_nlink]


def file_bytes(path):
    before=identity(path);raw=path.read_bytes();same(identity(path),before,'input changed during read')
    return raw,before


def tool_identity(path):
    # Preserve the requested Python/Lake symlink spelling and its real target.
    s=path.lstat();target=path.resolve(strict=True)
    return dict(requested=str(path),canonical=str(target),link=[s.st_dev,s.st_ino,s.st_size,
        s.st_mtime_ns,s.st_ctime_ns,s.st_mode],target=identity(target))


def substitute(value, source):
    if type(value) is list:return [substitute(v,source) for v in value]
    if type(value) is dict:
        result={k:substitute(v,source) for k,v in value.items()}
        if type(result.get('function')) is dict and result['function'].get('file')=='/oracle/source.vive':
            result['function']['file']=source
        return result
    return value


def dependencies(request, source, provider, approval, interface):
    s,p=request['source'],request['provider'];encoded=canonical(interface)
    return dict(kind='internal-captured-bridge-dependencies/1',public_revision=False,
        capture=dict(installation=INSTALLATION,member_count=38,compiler_revision=approval['compiler_revision'],
            source_bytes=approval['source_bytes'],objects=sorted([[r['module'],r['blob']] for r in approval['members']])),
        source=dict(requested=s,canonical_entry=s,files=[dict(logical=s,canonical=s,bytes=len(source),blob=blob(source))]),
        provider=dict(requested=p,canonical_entry=p,files=[dict(canonical=p,bytes=len(provider),blob=blob(provider))],
            interface_blob=blob(encoded),interface_bytes=len(encoded)),
        query=dict(artifact_blob='720751b17e2af30bb204c480952f007eec9962aa',artifact_bytes=37839408,
            build_record_blob='94f750fb6cdd88930206e962e282fb6b2fd83474',
            historical_build='540c6c0c66f4e9baa93104aa3425f636ea90939b',
            historical_Core_tree='babafb062254710ec3592f853e8a8a4b1271777b',checked_queries=2,
            requested_artifact=request['artifact'],requested_build_record=request['build_record'],
            authority='captured profile literals; same sealed read-only FD for both queries'),
        selection=request['selection'],source_profile='readonly-bytes',
        source_graph_limits=dict(modules=32,bytes=262144,depth=16,per_file_bytes=65536),
        limits=dict(max_bindings=32,max_walk_entries=8192,provider_files=128,provider_bytes=4194304,
            query_stdout=33554432,query_stderr=65536,query_seconds=120),anchor=str(Path(s).parent),
        trust='Separate trusted loader/bootstrap, Python/stdlib, kernel exec/seals, dynamic runtime and source filesystem; '
              'historical build assertion is not source equivalence; no public basis or runtime/native theorem')


class AssociationRefused(ValueError):
    pass


def admit(spec, request_raw, offered_request, wire, transport):
    # Internal fixed qualifier only. No user request/callback can supply W to a worker.
    if canonical(decode(request_raw))!=canonical(offered_request) or canonical(offered_request)!=canonical(spec['request']):
        raise AssociationRefused('request-association')
    need(type(wire) is bytes and 0<len(wire)<=16384 and wire.endswith(b'\n') and
         wire.count(b'\n')==1,'full outer16KiB frame failed')
    reply=decode(wire)
    same(set(reply),{'status','installation','runtime','configured_members','loaded_members','result'},'outer schema')
    same([reply['status'],reply['installation'],reply['configured_members']],['ok',INSTALLATION,38],'wrong installed worker')
    same({k:reply[k] for k in ('runtime','loaded_members')},transport,'complete runtime/loaded-member metadata differs')
    result=reply['result']
    same(set(result),{'status','facts','dependencies','query_admission','core_admission','public_basis'},'partial result')
    same([result[k] for k in ('status','query_admission','core_admission','public_basis')],
        ['collected-internal-captured-bridge','checked-provider-observations','not-run',False],'wrong observation scope')
    if canonical(result['dependencies']['source'])!=canonical(spec['dependencies']['source']):
        raise AssociationRefused('source-association')
    same(result['facts'],spec['facts'],'complete manual facts differ')
    same(result['dependencies'],spec['dependencies'],'complete independent dependencies differ')
    return reply


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision','receiver-approval-git','ordinary-build-approval-git','prerequisites-blob','lake'):
        parser.add_argument('--'+name,required=True)
    for name in ('output','prerequisites','build-report','artifact','build-record'):
        parser.add_argument('--'+name,type=Path,required=True)
    args=parser.parse_args();out=args.output.absolute()
    need(out.resolve()==out and out.is_relative_to(ROOT/'.local') and not out.exists(),'fresh canonical ignored output required')
    out.mkdir(mode=0o700)
    report=dict(format='focused-facts-edit-integration/1',status='running',contract=CONTRACT,oracle=FACTS,
        source_revision=args.source_revision,receiver_approval_git=args.receiver_approval_git,python_optimize=sys.flags.optimize,
        argv=sys.argv,cwd=str(Path.cwd()),actors=[],planned_actors=[],completed=[],captures=[],controls=[],
        loaded_objects=[],git_reads=[],guards=[],workspace_transitions=[],publications=[],limits=LIMITS,first_failure=None,
        runtime_replays=0,client_Core_admission='not-run',public_basis=False)
    watched,work,tool_state,store_state,owned_modules={},{},{},{},[]
    current='source-authority'
    def save():
        temporary=out/'report.next.json'
        with temporary.open('x') as stream:
            json.dump(report,stream,sort_keys=True,separators=(',',':'),allow_nan=False);stream.write('\n')
            stream.flush();os.fsync(stream.fileno())
        temporary.replace(out/'report.json')
    def retain(path,raw,mode=0o644,mutable=False):
        need(path.is_relative_to(out) and path!=out,'evidence escaped task')
        path.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        with path.open('xb') as stream:stream.write(raw)
        path.chmod(mode);actual,info=file_bytes(path);same(actual,raw,'retained readback differs')
        (work if mutable else watched)[path]=(raw,info);return path
    def git(*argv):
        need(argv[0] in ('show','rev-parse','status','check-ignore','diff'),'non-read-only Git')
        row=dict(argv=['git',*argv],cwd=str(ROOT),outcome='attempted');report['git_reads'].append(row);save()
        try:done=subprocess.run(['git',*argv],cwd=ROOT,capture_output=True,timeout=60)
        except BaseException as error:
            row['outcome']=type(error).__name__
            for channel in ('stdout','stderr'):
                retain(out/'git-failures'/str(len(report['git_reads']))/(channel+'.bin'),getattr(error,channel,b'') or b'')
            save();raise
        row.update(outcome='completed',returncode=done.returncode,stdout_bytes=len(done.stdout),
                   stdout_blob=blob(done.stdout),stderr_bytes=len(done.stderr),stderr_blob=blob(done.stderr))
        if done.returncode or done.stderr:
            for channel in ('stdout','stderr'):retain(out/'git-failures'/str(len(report['git_reads']))/(channel+'.bin'),getattr(done,channel))
        save()
        need(done.returncode==0 and not done.stderr,'Git read failed');return done.stdout
    def source(pin,path,expected=None):
        raw=git('show',pin+':'+path)
        if expected is not None:same(blob(raw),expected,'wrong fixed Git source')
        target=out/'used-source'/pin/path
        if target in watched:same(watched[target][0],raw,'retained source changed')
        else:retain(target,raw)
        return raw
    def load(name,pin,path,expected):
        need(name not in sys.modules,'module already imported: '+name)
        raw=source(pin,path,expected);module=types.ModuleType(name);module.__file__=str(ROOT/path)
        sys.modules[name]=module;owned_modules.append(name)
        exec(compile(raw,'git:'+pin+':'+path,'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__)
        report['loaded_objects'].append(dict(module=name,git=pin,path=path,blob=blob(raw),bytes=len(raw)))
        return module
    def inventory():
        paths={p for p in (out/'work').rglob('*') if not p.is_dir()}
        same(paths,set(work),'workspace inventory changed')
        same({p for p in (out/'work').rglob('*') if p.is_dir()},
             {p.parent for p in work},'workspace directory inventory changed')
        return {str(p):dict(blob=blob(file_bytes(p)[0]),identity=identity(p)) for p in paths}
    def watch_store(directory):
        same(set(directory.iterdir()),{directory/'snapshot.json'},'extra FileStore member')
        store_state[directory]=file_bytes(directory/'snapshot.json')
    def guard(label):
        same(git('rev-parse','HEAD').decode().strip(),args.source_revision,'HEAD changed')
        same(git('status','--porcelain','--untracked-files=normal'),b'','dirty producing Source')
        for path,(raw,info) in [*watched.items(),*work.items()]:
            now,identity_now=file_bytes(path);same([now,identity_now],[raw,info],'bound bytes/identity changed')
        if (out/'work').exists():inventory()
        for path,expected in tool_state.items():same(tool_identity(path),expected,'tool identity changed')
        if (out/'stores').exists():same(set((out/'stores').iterdir()),set(store_state),'store directory inventory changed')
        for directory,(raw,info) in store_state.items():
            same(set(directory.iterdir()),{directory/'snapshot.json'},'store inventory changed')
            now,actual=file_bytes(directory/'snapshot.json');same([now,actual],[raw,info],'store changed outside publication')
        report['guards'].append(label);save()
    def actor(spec):
        nonlocal current
        current=spec['label'];guard('before:'+current)
        row=dict(spec,outcome='attempted');report['actors'].append(row);save()
        try:done=process.run_process(spec['argv'],cwd=ROOT,env=spec['environment'],timeout=300,binary=True)
        except BaseException as error:
            row['outcome']=type(error).__name__
            for channel in ('stdout','stderr'):retain(out/'streams'/current/(channel+'.bin'),getattr(error,channel,b'') or b'')
            save();raise
        row.update(outcome='completed',returncode=done.returncode)
        for channel,raw in [('stdout',done.stdout),('stderr',done.stderr)]:
            path=retain(out/'streams'/current/(channel+'.bin'),raw)
            row[channel]=dict(path=str(path),bytes=len(raw),blob=blob(raw))
        save();same(done.returncode,0,'unexpected target exit');same(done.stderr,b'','unexpected target stderr')
        return done,row
    def validated(row):
        row['validated']=True;report['completed'].append(row['label']);guard('validated:'+row['label'])
    save()
    try:
        for value in (args.source_revision,args.receiver_approval_git,args.ordinary_build_approval_git,args.prerequisites_blob):
            need(re.fullmatch('[0-9a-f]{40}',value),'full trusted Git/source identities required')
        need(sys.flags.optimize in (0,1) and sys.platform=='linux','normal/-O Linux qualifier only')
        need(Path(__file__).resolve()==ROOT/PUBLIC,'promote/commit reviewed receiver first')
        same(git('check-ignore',str(out.relative_to(ROOT))).strip(),str(out.relative_to(ROOT)).encode(),'output not ignored')
        approval=decode(source(args.receiver_approval_git,HERE+'receiver-approval.json'))
        same(set(approval),{'schema','contract_revision','oracle_revision','receiver','helpers','trust'},'receiver approval shape')
        same([approval['schema'],approval['contract_revision'],approval['oracle_revision']],
            ['focused-facts-edit-receiver-source-approval/1',CONTRACT,FACTS],'wrong external receiver approval')
        same(approval['helpers'],[dict(module=n,git=g,path=p,blob=b) for n,g,p,b in HELPERS],'wrong independently reviewed helper closure')
        own=approval['receiver'];same(own['path'],PUBLIC,'wrong approved receiver path')
        raw=source(own['git'],PUBLIC,own['blob']);same(len(raw),own['bytes'],'receiver size differs')
        same(raw,Path(__file__).read_bytes(),'executing source is not Root approved')
        same(source(args.source_revision,PUBLIC),raw,'receiver not bound to producing HEAD')
        watched[ROOT/PUBLIC]=file_bytes(ROOT/PUBLIC);report['receiver_approval']=approval
        source(CONTRACT,HERE+'INTEGRATION.md','ef29d5f5c714889e1c2d4323cdd005719480d318')
        e,recipe,_,integrity,process=[load(*row) for row in HELPERS]
        packet=decode(source(FACTS,HERE+'oracle.json','dc9a6593d19f21b5c88ecb4631a6a29a65582041'))
        def input_json(name):
            row=packet['inputs'][name];return decode(source(row['git'],row['path'],row['blob']))
        cases,plan,seed=input_json('cases'),input_json('runtime_plan'),input_json('original_source')
        provider_input=packet['inputs']['provider']
        provider_raw=source(provider_input['git'],provider_input['path'],provider_input['blob'])
        interface=integrity.interface(False)
        # Complete Source compiler and unchanged ordinary editor correspondence, before targets.
        same(git('rev-parse',args.source_revision+':surface/compiler').decode().strip(),
            '87413568d73ce8a41b44094f66e75e8729b9242d','captured/ordinary compiler delta requires review')
        same(git('diff','--name-only','79efa1e62c6565ee73287b276a642b760d650aec',args.source_revision,'--',
            'surface/compiler','surface/vive','surface/tools/edit.py','surface/tools/edit_command.py',
            'surface/tools/resource_edit.py','surface/tools/context.py','surface/tools/provider_snapshot.py'),b'',
            'unreviewed ordinary/captured or editor source delta')
        for path in ('surface/vive','surface/tools/edit.py','surface/tools/edit_command.py','surface/tools/resource_edit.py',
                     'surface/tools/context.py','surface/tools/provider_snapshot.py'):
            raw=source(args.source_revision,path);same(file_bytes(ROOT/path)[0],raw,'checkout tool differs from Git')
            watched[ROOT/path]=file_bytes(ROOT/path)
        for path in ('surface/__init__.py','surface/tools/__init__.py'):
            need(not (ROOT/path).exists() and not (ROOT/path).is_symlink(),'unreviewed namespace initializer')
        # Root's launch selects this exact prerequisite manifest only AFTER the prior audit/gates.
        raw,info=file_bytes(args.prerequisites.absolute());same(blob(raw),args.prerequisites_blob,'unapproved prerequisite manifest')
        prerequisites=decode(raw);retain(out/'prerequisites.json',raw)
        watched[args.prerequisites.absolute()]=(raw,info)
        same(set(prerequisites),{'schema','runtime','editor','REAL'},'prerequisite manifest shape')
        same(prerequisites['schema'],'root-approved-focused-facts-edit-prerequisites/1','prerequisite schema')
        prior={}
        for category in ('runtime','editor','REAL'):
            entries=[prerequisites[category]] if category=='runtime' else prerequisites[category]
            same(len(entries),1 if category=='runtime' else 2,'missing prior modes')
            for entry in entries:
                path=Path(entry['path']);raw,info=file_bytes(path);same(blob(raw),entry['blob'],'prior report differs from Root selection')
                data=e.decode(raw,floats=True);retain(out/'prerequisites'/category/(str(data['python_optimize'])+'.json'),raw)
                watched[path]=(raw,info);mode=data['python_optimize'];need(type(mode) is int and mode in (0,1),'bad prior mode')
                need((category,mode) not in prior,'duplicate prerequisite mode');prior[category,mode]=(data,entry)
                same(data['first_failure'],None,'failed prerequisite')
                if category=='runtime':
                    same(entry['auditor_git'],'c15eba2ba13f2f9a5f3e49eeb211fbc3c502d02c','unreviewed prior auditor')
                    same([data[k] for k in ('source_revision','status','failures','remaining_outputs')],
                        [e.RUNTIME,'passed-focused-edited19-Source-Core-Reference-native',[],[]],'runtime prerequisite incomplete')
                    same([len(data[k]) for k in ('commands','validated_stages','cleanup','observations')],[1064,1064,108,456],'runtime coverage')
                    same([data[k] for k in ('fixture_revision','actual_core_tools_built_from','core_tree')],
                        [e.CASES,e.BUILD,e.CORE_TREE],'runtime source/build provenance differs')
                elif category=='editor':
                    same(data['status'],'passed-focused-six-editor-transactions-only','editor prerequisite incomplete')
                    same([len(data[k]) for k in ('actors','completed')],[74,76],'editor coverage')
                    need(all(a.get('validated') is True for a in data['actors']),'partial editor actors')
                    same(data['host_mutations'],2,'missing editor causal mutations')
                    same([data[k] for k in ('fixture_revision','plan_revision','runtime_revision')],
                        [e.CASES,e.PLAN,e.RUNTIME],'editor input provenance differs')
                    source(data['source_revision'],'surface/tests/context/focused-edits/editor.py',HELPERS[0][3])
                else:
                    same([data[k] for k in ('status','real_gate','worker_actors','refusal_controls_total','open_REAL_controls')],
                        ['passed-bounded-REAL-composition','complete-at-frozen-bounded-scope',8,10,[]],'REAL prerequisite incomplete')
                    need(all(a.get('validated') is True for a in data['actors']),'partial REAL actors')
                    same(data['contract'],'806630fe046d8da1bbfe7062134ff39ec0039b33','REAL contract differs')
                    same(data['receiver_approval']['receiver']['blob'],'f86fb819b5bae53720555c3f0ddc5f066c615dd8','REAL receiver differs')
        same({m for category,m in prior if category=='editor'},{0,1},'missing editor mode')
        same({m for category,m in prior if category=='REAL'},{0,1},'missing REAL mode')
        runtime,runtime_entry=next(value for (category,_),value in prior.items() if category=='runtime')
        real,real_entry=prior['REAL',sys.flags.optimize]
        historical=Path(real_entry['root'])/'A04-ordinary/W.jsonl';raw,info=file_bytes(historical)
        same(blob(raw),next(r['W_blob'] for r in real['captures'] if r['state']=='A04'),'historical transport object differs')
        old_reply=decode(raw);transport={k:deepcopy(old_reply[k]) for k in ('runtime','loaded_members')}
        same(transport['runtime']['optimize'],sys.flags.optimize,'wrong prior runtime mode')
        same(transport['runtime']['version'],list(sys.version_info[:3]),'runtime changed since qualified REAL')
        watched[historical]=(raw,info)
        report['transport_prerequisite']=dict(path=str(historical),blob=blob(raw),reused_fields=['runtime','loaded_members'],
            trust='Root-selected qualified REAL transport metadata only; no observed facts/dependencies supply expectations.')
        report['prerequisite_trust']='Root-selected exact manifest attests prior full runtime audit and completed editor/REAL gates; this receiver does not rerun those readers/targets.'
        # Current ordinary build/ELFs are approved separately. Old63560 receipts
        # above remain historical; they never authorize new Core/tool objects.
        build_raw,info=file_bytes(args.build_report.absolute());build=e.decode(build_raw,floats=True)
        build_approval=decode(source(args.ordinary_build_approval_git,HERE+'ordinary-build-approval.json'))
        same(set(build_approval),{'schema','contract_revision','build','current_core_tree','review','trust'},'ordinary build approval shape')
        same([build_approval['schema'],build_approval['contract_revision']],
            ['focused-facts-edit-ordinary-build-approval/1',CONTRACT],'wrong Root ordinary build approval')
        frozen_build=build_approval['build']
        same(blob(build_raw),frozen_build['report_blob'],'actual build receipt is not independently approved')
        for field in ('revision','core_tree','command','cwd','targets','tool_artifacts'):
            same(build[field],frozen_build[field],'ordinary build differs from independent approval: '+field)
        same([build[k] for k in ('status','revision','core_tree','exit_code','targets')],
            ['passed',frozen_build['revision'],frozen_build['core_tree'],0,['vive','declarations','nativeC']],'wrong coherent actual build')
        same(args.lake,build['command'][0],'wrong Lake')
        same(git('rev-parse',build['revision']+':core').decode().strip(),build['core_tree'],'build source tree differs')
        current_core=git('rev-parse','HEAD:core').decode().strip()
        same(current_core,build_approval['current_core_tree'],'unreviewed current Core source tree')
        review=build_approval['review']
        same(set(review),{'from_runtime_build','reason','build_to_current_paths'},'Core review record shape')
        same(review['from_runtime_build'],e.BUILD,'historical runtime build relabeled')
        need(type(review['reason']) is str and bool(review['reason']),'explicit current/historical Core review required')
        delta=git('diff','--name-only',build['revision'],args.source_revision,'--','core').decode().splitlines()
        same(delta,review['build_to_current_paths'],'unreviewed build/current Core delta')
        need(all(path in ('core/spec/SPEC.md','core/spec/SPEC.html') for path in delta),
             'ordinary tool build must cover all executable Core source; only explicitly reviewed paired spec delta allowed')
        retain(out/'build.json',build_raw);watched[args.build_report.absolute()]=(build_raw,info)
        report['Core_build']=dict(revision=build['revision'],tree=build['core_tree'],actual=build['tool_artifacts'],
            current_tree=current_core,reviewed_delta=delta,approval_git=args.ordinary_build_approval_git,
            approval=build_approval,trust='Actual new build/source correspondence; old runtime remains at63560; no native equivalence theorem.')
        same([row['path'] for row in build['tool_artifacts']],
            [str(ROOT/'core/.lake/build/bin'/name) for name in ('vive','declarations','nativeC')],
            'all three ordered actual ELF objects are required')
        for name,row in zip(('vive','declarations','nativeC'),build['tool_artifacts']):same(e.elf(ROOT/'core/.lake/build/bin'/name),row,'actual ELF changed')
        for path in [Path(sys.executable).absolute(),Path(args.lake),*(ROOT/'core/.lake/build/bin'/n for n in ('vive','declarations','nativeC'))]:
            need(os.access(path,os.X_OK),'nonexecutable tool');tool_state[path]=tool_identity(path)
        artifact,record=args.artifact.absolute(),args.build_record.absolute()
        for path,expected in [(artifact,'720751b17e2af30bb204c480952f007eec9962aa'),(record,'94f750fb6cdd88930206e962e282fb6b2fd83474')]:
            raw,info=file_bytes(path);same(blob(raw),expected,'wrong historical query input')
            if path==artifact:same(len(raw),37839408,'historical ELF size');tool_state[path]=tool_identity(path)
            else:watched[path]=(raw,info);retain(out/'historical-build-record.json',raw)
        need(all(not os.path.samefile(artifact,ROOT/'core/.lake/build/bin'/name)
                 for name in ('vive','declarations','nativeC')),
             'historical query artifact must remain separately retained from current same-byte tools')
        pa=decode(source(PRESENTER,REAL+'presenter-approval.json','79917034dd7d60e2fb531b340efd4c9283f8649e'))
        sa=decode(source(STORE,REAL+'store-approval.json'))
        same([pa['schema'],sa['schema']],['focused-presenter-source-approval/0','focused-store-source-approval/0'],'wrong source approval schemas')
        same(sa['dependency_approval'],dict(git=PRESENTER,path=REAL+'presenter-approval.json'),'store dependency approval')
        expected_modules=[('surface.tools.custody_format','96b86103cce856ae6860ed24e6e19d398914dcd2'),
            ('surface.tools.focused_delivery','be91851cc95742f6e287311d668905ac38666c84'),
            ('surface.tools.focused_store','754087fc35190a05348d809ad4ab9d8035a57fbf')]
        offered={r['path'][:-3].replace('/','.'):r for r in [*pa['modules'],sa['module']]}
        same({n:r['blob'] for n,r in offered.items()},dict(expected_modules),'wrong external presentation objects')
        need(not any(n=='surface' or n.startswith('surface.') for n in sys.modules),'mutable Surface already imported')
        for name in ('surface','surface.tools'):
            module=types.ModuleType(name);module.__path__=[];sys.modules[name]=module;owned_modules.append(name)
            if '.' in name:sys.modules['surface'].tools=module
        loaded=[]
        for name,expected in expected_modules:
            row=offered[name];same(row['blob'],expected,'unapproved presenter/store member')
            module=load(name,row['git'],row['path'],expected);same(len(source(row['git'],row['path'])),row['bytes'],'wrong member size')
            setattr(sys.modules['surface.tools'],name.rsplit('.',1)[1],module);loaded.append(module)
        codec,delivery,storage=loaded
        same(recipe.APPROVAL_GIT,APPROVAL,'wrong external production approval')
        production,profile,approval_raw=recipe.approved(ROOT)
        installation,metadata=recipe.capture(ROOT,out)
        same((installation/'approval.json').read_bytes(),approval_raw,'worker approval changed')
        recipe.verify_offered_profile(ROOT,decode((installation/'profile.json').read_bytes()))
        same(metadata['installation'],INSTALLATION,'wrong unchanged38 installation')
        bundle=decode((installation/'bundle.json').read_bytes())
        same([r['module'] for r in bundle['members']],[r['module'] for r in production['members']],'bundle inventory')
        for supplied,approved in zip(bundle['members'],production['members']):
            raw=base64.b64decode(supplied['source_b64'],validate=True);same([blob(raw),len(raw)],[approved['blob'],approved['bytes']],'bundle source differs')
        same(blob((installation/'captured_loader.py').read_bytes()),production['bootstrap']['blob'],'wrong separate loader')
        for path in installation.iterdir():watched[path]=file_bytes(path)
        report.update(installation=metadata,presenter_approval=pa,store_approval=sa)
        provider=retain(out/'providers/reader.vive',provider_raw)
        runtime_root=Path(runtime_entry['root']);need(runtime_root.resolve()==runtime_root,'canonical audited runtime root')
        records={r['id']:r for r in packet['records']};same([len(records),len(packet['records'])],[12,12],'manual record inventory')
        units={(r['case'],r['edition']):r for r in plan['Source_units']};items=[];specs=[]
        env=dict(PATH=str(Path(args.lake).parent)+':/usr/bin:/bin',LANG='C.UTF-8',LC_ALL='C.UTF-8',TZ='UTC',PYTHONDONTWRITEBYTECODE='1')
        worker_env={'LC_ALL':'C','TZ':'UTC'};py=[str(Path(sys.executable).absolute()),'-B',*(['-O'] if sys.flags.optimize else [])]
        def add(label,kind,argv,environment=env,**extra):
            spec=dict(label=label,kind=kind,argv=argv,cwd=str(ROOT),environment=environment,**extra);specs.append(spec);return spec
        snapshot_argv=[str(ROOT/'core/.lake/build/bin/declarations'),'--snapshot',str(provider)]
        add('provider-snapshot-before','snapshot',snapshot_argv)
        for case in cases['cases']:
            code=case['id'][:3];before=e.source_text(e.edits(seed['fixtures']['client.vive'],case['prepare']))
            after=e.source_text(e.edits(e.edits(seed['fixtures']['client.vive'],case['prepare']),case['after']))
            path=retain(out/'work'/code/'client.vive',before,0o640,True)
            entry=case['entry_to_edit'];old_body=e.body(before,entry);new_body=e.body(after,entry)
            need(before.count(old_body.encode())==1 and before.replace(old_body.encode(),new_body.encode(),1)==after,'body splice differs')
            body_path=retain(out/'work'/code/'good.txt',new_body.encode(),mutable=True)
            item=dict(code=code,case=case['id'],path=path,before=before,after=after,entry=entry,captures={})
            for edition,raw in [('before',before),('after',after)]:
                unit=units[case['id'],edition];record_literal=records[code+'-'+edition]
                same([blob(raw),len(raw)],[unit['blob'],unit['bytes']],'Source differs from frozen runtime plan')
                same([blob(raw),len(raw)],[record_literal['source']['blob'],record_literal['source']['bytes']],'facts input differs')
                prior_raw,info=file_bytes(runtime_root/unit['path']);same(prior_raw,raw,'audited runtime Source bytes differ')
                watched[runtime_root/unit['path']]=(prior_raw,info)
                retain(out/'materialized'/code/(edition+'.vive'),raw)
                request=dict(schema='internal-captured-bridge-request/1',source=str(path),provider=str(provider),
                    artifact=str(artifact),build_record=str(record),selection=deepcopy(record_literal['selection']))
                directory=out/'observations'/(code+'-'+edition)
                request_path=retain(directory/'request.json',canonical(request)+b'\n')
                facts=substitute(record_literal['expected_facts'],str(path))
                need('/oracle/source.vive' not in canonical(facts).decode(),'unsubstituted function.file')
                expected=dict(request=request,facts=facts,dependencies=dependencies(request,raw,provider_raw,production,interface))
                retain(directory/'expected.json',canonical(expected)+b'\n')
                item[edition+'_expected']=expected;item[edition+'_request_path']=request_path
            def capture_spec(edition):
                argv=[py[0],'-I','-S','-B',*(['-O'] if sys.flags.optimize else []),str(installation/'captured_loader.py'),
                    str(installation/'profile.json'),str(installation/'bundle.json'),str(item[edition+'_request_path'])]
                add(code+'-'+edition,'capture',argv,worker_env,workspace=code,edition=edition)
            capture_spec('before')
            options=['--core-library',str(provider),'--lake',args.lake,'--core-query','compiled']
            add(code+'-inspect','inspect',[*py,str(ROOT/'surface/vive'),'edit','inspect',str(path),'--entry',entry,*options],workspace=code)
            token=e.revisions(before,provider_raw,provider)[0]
            add(code+'-apply','apply',[*py,str(ROOT/'surface/vive'),'edit','apply',str(path),'--entry',entry,
                '--expect',token,'--body-file',str(body_path),*options],workspace=code)
            capture_spec('after');items.append(item)
        add('provider-snapshot-after','snapshot',snapshot_argv)
        same(len(specs),26,'changed fixed26 actor plan');report['planned_actors']=specs
        report['source_objects']={p:git('rev-parse',args.source_revision+':'+p).decode().strip() for p in ('core','surface/compiler','surface/tools','surface/vive')}
        by_code={item['code']:item for item in items};(out/'stores').mkdir(mode=0o700)
        guard('fixed-all12-expectations-bodies-revisions-prerequisites-and26actors-before-targets')
        def present(item,edition,expected,request_raw,reply,wire):
            directory=out/'observations'/(item['code']+'-'+edition)
            same(delivery.expanded(wire),wire,'expanded changed W')
            retain(directory/'expanded.jsonl',wire)
            prepared=delivery.prepare(deepcopy(expected['request']),deepcopy(reply),wire,deepcopy(pa['presenter']))
            same(codec.decode(decode(prepared.focus)['facts']),expected['facts'],'focused lost manual facts')
            store_path=out/'stores'/item['code']
            with storage.FileStore(store_path,create=edition=='before') as store:
                focused=delivery.publish(prepared,store)
                publication=dict(status=store.durability_status,confirmed=store.durability_confirmed,
                    error=store.durability_error,cleanup_error=store.cleanup_error)
                # Preserve the observed publication before close/reopen/durability
                # checks can fail. A published-but-unconfirmed store is not rollback.
                report['publications'].append(dict(id=item['code']+'-'+edition,
                    publication=publication,F_blob=blob(focused),R_blob=blob(prepared.receipt)))
                retain(directory/'F.jsonl',focused);retain(directory/'R.jsonl',prepared.receipt)
                save()
            watch_store(store_path)
            same(focused,prepared.focus,'publication changed F')
            receipt=decode(prepared.receipt)
            same(receipt['request'],expected['request'],'receipt request differs');same(receipt['reply'],reply,'receipt loses full reply')
            capture=dict(request=deepcopy(expected['request']),request_raw=request_raw,reply=reply,W=wire,
                R=prepared.receipt,reference=prepared.reference,wire_ref=receipt['original_wire'])
            item['captures'][edition]=capture
            with storage.FileStore(store_path) as reopened:
                for old in item['captures'].values():
                    same(delivery.lookup(old['reference'],reopened),old['R'],'reopened historical R differs')
                    same(delivery.original(old['wire_ref'],reopened),old['W'],'reopened historical W differs')
            same(publication,dict(status='published-fsync-confirmed-on-this-host',confirmed=True,error=None,cleanup_error=None),
                 'normal publication durability unconfirmed; preserve published bytes')
            report['captures'].append(dict(id=item['code']+'-'+edition,request_blob=blob(request_raw),W_blob=blob(wire),
                W_bytes=len(wire),F_blob=blob(focused),R_blob=blob(prepared.receipt),reference=prepared.reference,
                publication=publication,reopened_editions=list(item['captures']),Source_blob=blob(item[edition])))
        for spec in specs:
            if spec['kind']=='snapshot':
                done,row=actor(spec);snapshot=decode(done.stdout)
                same(set(snapshot),{'version','entry','sources','interface'},'complete current snapshot schema')
                same(snapshot,dict(version=1,entry=str(provider),sources=[[str(provider),provider_raw.decode()]],interface=interface),
                     'historical/current full Reader interface/closure differ')
                validated(row);continue
            item=by_code[spec['workspace']];path=item['path'];before_inventory=inventory()
            same(file_bytes(path)[0],item['before'] if spec['kind'] in ('inspect','apply') or spec.get('edition')=='before' else item['after'],
                 'wrong transaction entry Source bytes')
            done,row=actor(spec)
            if spec['kind']=='capture':
                edition=spec['edition'];expected=item[edition+'_expected'];request_raw=file_bytes(item[edition+'_request_path'])[0]
                reply=admit(expected,request_raw,expected['request'],done.stdout,transport)
                retain(out/'observations'/(item['code']+'-'+edition)/'W.jsonl',done.stdout)
                present(item,edition,expected,request_raw,reply,done.stdout)
            else:
                value=decode(done.stdout);raw=item['before'] if spec['kind']=='inspect' else item['after']
                if spec['kind']=='apply':
                    actual,info=file_bytes(path);same(actual,raw,'published Source is not exact frozen after')
                    same([stat.S_IMODE(info[5]),info[6],info[7]],[0o640,os.getuid(),1],'publication custody/mode')
                    work[path]=(actual,info)
                    report['workspace_transitions'].append(dict(case=item['case'],before=before_inventory,after=inventory(),
                        Source_before=blob(item['before']),Source_after=blob(raw)))
                revision,p_revision=e.revisions(raw,provider_raw,provider)
                expected=dict(profile='scalar-0',experiment='provider-bound-edit-v1',revision_scope='surface-source-graph-and-core-provider-closure',
                    provider_revision=p_revision,core_admission='not-run',boundaries=e.EDIT_BOUNDARY,
                    validation='surface-check-passed',revision=revision)
                if spec['kind']=='inspect':expected.update(entry=item['entry'],body=e.body(raw,item['entry']))
                else:expected.update(status='applied',durability='fsync-completed')
                same(value,expected,'complete ordinary edit/body/revision/durability contract differs')
            validated(row)
        # Two local host-only association faults. The unmodified fresh after data
        # pass immediately before each fault; faults never reach prepare/publish.
        for label,code,reason in [('old-E05-history-as-after','E05','source-association'),
                                  ('E01-after-W-with-before-request','E01','request-association')]:
            current=label;item=by_code[code];expected=item['after_expected'];positive=item['captures']['after']
            guard('before:'+label)
            admit(expected,positive['request_raw'],positive['request'],positive['W'],transport)
            before_catalog=file_bytes(out/'stores'/code/'snapshot.json');before_inventory=set((out/'stores'/code).iterdir())
            offered=item['captures']['before'];wire=offered['W'] if code=='E05' else positive['W']
            directory=out/'controls'/label
            retain(directory/'offered-request.json',offered['request_raw']);retain(directory/'offered-W.jsonl',wire)
            try:admit(expected,offered['request_raw'],offered['request'],wire,transport)
            except AssociationRefused as error:same(str(error),reason,'wrong association refusal cause')
            else:raise ValueError('association fault accepted')
            same(file_bytes(out/'stores'/code/'snapshot.json'),before_catalog,'association fault changed catalog bytes/identity')
            same(set((out/'stores'/code).iterdir()),before_inventory,'association fault changed store inventory')
            report['controls'].append(dict(label=label,positive='unchanged fresh after full admission immediately before fault',
                reason=reason,worker_actors=0,successful_F_or_reference_released=False,publication_attempted=False,
                offered_request_blob=blob(offered['request_raw']),offered_W_blob=blob(wire)))
            guard('refused:'+label)
        same(report['completed'],[s['label'] for s in specs],'partial/reordered fixed actor plan')
        same([len(report['actors']),len(report['captures']),len(report['controls']),len(report['publications'])],[26,12,2,12],'wrong bounded coverage')
        need(all(a.get('validated') is True for a in report['actors']),'partial actor')
        for item in items:same(file_bytes(item['path'])[0],item['after'],'final Source differs')
        for name,row in zip(('vive','declarations','nativeC'),build['tool_artifacts']):same(e.elf(ROOT/'core/.lake/build/bin'/name),row,'final ELF object changed')
        same(blob(file_bytes(artifact)[0]),'720751b17e2af30bb204c480952f007eec9962aa','historical query ELF changed')
        report.update(status='passed-bounded-focused-facts-edit-integration',worker_actors=12,
            checked_provider_queries_worker_reported=24,ordinary_CLI_actors=12,current_provider_snapshots=2,
            presentation_paths=24,local_host_only_refusals=2)
        guard('final');print(report['status']);return 0
    except BaseException as error:
        report.update(status='failed-focused-facts-edit-integration',first_failure=dict(stage=current,type=type(error).__name__,message=str(error)))
        try:guard('failure-final')
        except BaseException as final_error:report['final_guard_error']=dict(type=type(final_error).__name__,message=str(final_error))
        save();raise
    finally:
        for name in reversed(owned_modules):sys.modules.pop(name,None)
        save()


if __name__=='__main__':raise SystemExit(main())
