# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Data-only inspection of the fixed completed two-worker stdin gate."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import stat
import sys

sys.dont_write_bytecode = True
ROOT = Path('/home/shahzad/~~/vive')
RUN = Path('/tmp/vive-custody-runner-live-20261108-01')
CASE = Path('/tmp/vive-parser95df-positive-20261108-01')
INSTALLED = Path('/tmp/vive-parser95df-encoding-20261108-01/installation')
MANUAL = ROOT/'surface/tests/context/scope-origins/captured/parser95df/positives'
PRODUCER = '154aca014eff30787c3c4ea04d4ccdf682523677'
REPORT = (71536, '86882cb6d013704dc866676ff54a8ee8029be5e4')
PRELAUNCH = (1110, 'fd5286598d393840377a08e19647e4859674cacc')
ENV = dict(PATH='/usr/sbin:/usr/bin:/bin', LC_ALL='C.UTF-8', TZ='UTC')
IMAGES = {
    'approval.json': (15882, 'b986224d996956bfdb54d78f4b0e4f695f54675c'),
    'bundle.json': (662030, 'bb2a74514c0b8589287c3e671d4d4ad08ca659c5'),
    'captured_loader.py': (9766, 'ba1ca5fe1d561ee85f720184e3cc8fb20169b805'),
    'manifest.json': (14826, 'cfcb75876d0026b5a587f295f8b86e7cc2dae528'),
    'profile.json': (8520, 'ea8967282c7550c9d400e1fa45568f83eb5c71a5'),
}


def need(value, reason):
    if not value:raise ValueError(reason)


def canonical(value, *, ascii=False):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=ascii,
                      allow_nan=False).encode('utf-8')


def same(actual, expected, reason):
    need(type(actual) is type(expected), reason)
    need(actual==expected if type(expected) is set else canonical(actual)==canonical(expected), reason)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def decode(raw):
    def pairs(rows):
        result={}
        for key,value in rows:need(key not in result,'duplicate JSON');result[key]=value
        return result
    def refuse(_):raise ValueError('integer JSON required')
    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs, parse_float=refuse, parse_constant=refuse)


def identity(info):
    return [info.st_dev,info.st_ino,info.st_size,info.st_mtime_ns,info.st_ctime_ns,info.st_mode]


def read(path, known=None, *, mode=None, historical=None):
    need(path.is_absolute() and path.resolve(strict=True)==path,'canonical selected file')
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_CLOEXEC|os.O_NONBLOCK|os.O_NOFOLLOW),'rb') as stream:
        before=os.fstat(stream.fileno());need(stat.S_ISREG(before.st_mode),'regular selected file')
        if known is not None:need(before.st_size==known[0],'selected file size: '+str(path))
        raw=stream.read(before.st_size+1)
        need(identity(before)==identity(os.fstat(stream.fileno()))==identity(path.lstat())
             and len(raw)==before.st_size,'selected file changed during read')
    if known is not None:need((len(raw),blob(raw))==tuple(known),'selected file object: '+str(path))
    if mode is not None:need(stat.S_IMODE(before.st_mode)==mode,'selected file mode: '+str(path))
    if historical is not None:same(identity(before),historical,'original identity differs: '+str(path))
    return raw


def members(root):
    need(root.is_absolute() and root.resolve(strict=True)==root,'canonical subtree')
    files=set();directories={'.'}
    for path in [root,*root.rglob('*')]:
        info=path.lstat();relative=path.relative_to(root).as_posix()
        need(not path.is_symlink(),'subtree alias')
        if stat.S_ISDIR(info.st_mode):directories.add(relative)
        else:need(stat.S_ISREG(info.st_mode),'subtree nonregular member');files.add(relative)
    return files,directories


def check_images(envelope):
    need(set(envelope)=={'bootstrap_b64','profile_b64','bundle_b64','request'},'stdin envelope keys')
    images={}
    for key,name in (('bootstrap_b64','captured_loader.py'),('profile_b64','profile.json'),('bundle_b64','bundle.json')):
        need(type(envelope[key]) is str,'stdin Base64 type')
        raw=base64.b64decode(envelope[key],validate=True)
        need((len(raw),blob(raw))==IMAGES[name],'stdin fixed image: '+name);images[name]=raw
    profile=decode(images['profile.json']);bundle=decode(images['bundle.json'])
    need(set(profile)=={'schema','namespaces','members','entrypoint'} and profile['schema']=='vive-captured-profile/1'
         and profile['namespaces']==['surface','surface.tools'] and profile['entrypoint']=='surface.tools.worker','full profile')
    need(blob(canonical(profile,ascii=True))=='865b5e815c8650e2206e69eae7a3e871f8c7dc37','profile identity')
    need(set(bundle)=={'schema','members'} and bundle['schema']=='vive-captured-bundle/1'
         and type(profile['members']) is list and type(bundle['members']) is list
         and len(profile['members'])==len(bundle['members'])==43,'bundle43')
    total=0;seen=set()
    for declared,row in zip(profile['members'],bundle['members']):
        need(set(declared)=={'module','path','package','blob'} and type(declared['package']) is bool,'profile member')
        name=declared['module'];need(type(name) is str and name not in seen,'unique profile module');seen.add(name)
        need(declared['path']==name.replace('.','/')+('/__init__.py' if declared['package'] else '.py'),'profile logical path')
        need(set(row)=={'module','source_b64'} and row['module']==name and type(row['source_b64']) is str,'bundle order/member')
        raw=base64.b64decode(row['source_b64'],validate=True);raw.decode('utf-8')
        need(blob(raw)==declared['blob'] and len(raw)<=262144,'bundle member bytes');total+=len(raw)
    need(total==493674,'full bundle source bytes')


def inspect(evidence):
    original=evidence is None
    manual=MANUAL if original else evidence/'manual';run=RUN if original else evidence/'run'
    case=CASE if original else evidence/'case';mode=None if original else 0o644
    manifest=decode(read(manual/'MANIFEST.json',(1133,'dd831c35f40f615dda45b4826a40c45ad7c44016'),mode=mode))
    names={r['path'] for r in manifest['files']};need(len(names)==len(manifest['files'])==7,'manual seven-file roster')
    if not original:same(members(manual)[0],names|{'MANIFEST.json'},'closed manual membership')
    data={r['path']:decode(read(manual/r['path'],(r['bytes'],r['blob']),mode=mode)) for r in manifest['files']}
    report=decode(read(run/'report.json',REPORT,mode=0o600 if original else 0o644))
    same([report[k] for k in ('schema','status','source_revision')],
         ['custody-stdin-two-workers/1','passed-two-stdin-workers',PRODUCER],'selected completed report')
    for key,value in dict(planned_workers=2,workers_completed=2,workers_validated=2,runner_calls=2,
            source_checks_predicted=2,snapshot_invocations_predicted=4,child_attempts_predicted=4,worker_reported_queries=4).items():same(report[key],value,'report count: '+key)
    same([report['independent_inner_process_count'],report['first_failure'],report['failures']],[None,None,[]],'no failure/independent count')
    same(report['guards'],['initial','before:P01/m0','after:P01/m0','before:P01/m1','after:P01/m1','final','finally'],'seven guards')
    same(report['caller_cwd'],str(ROOT),'caller cwd');same(report['caller_runtime'],data['HEADERS.json']['by_mode']['0']['runtime'],'caller runtime')
    same(report['initial_case_state'],report['final_case_state'],'historical complete case equality')
    literals={r['id']:r for r in data['ACTORS.json']['actors']};facts={r['id']:r['expected_facts'] for r in data['ORIGINAL-POSITIVES.json']['records']}
    need(len(report['planned'])==len(report['actors'])==2,'two complete actor lists')
    run_names={'report.json'};request_total=stdout_total=0
    for index,id in enumerate(('P01/m0','P01/m1')):
        literal=literals[id];request=literal['request'];planned=report['planned'][index];actor=report['actors'][index]
        launcher=planned['argv'][-1];need(type(launcher) is str and (len(launcher.encode()),blob(launcher.encode()))==(2832,'66bd5828055acbf9fdb9284098aacdc366db9a76'),'fixed launcher')
        argv=[str(ROOT/'.venv/bin/python'),'-I','-S','-B',*(['-O'] if index else []),'-c',launcher]
        spec=dict(index=index,id=id,mode=index,request=request,original_request_path=literal['request_path'],cwd=str(ROOT),environment=ENV,timeout=600,argv=argv)
        same(planned,spec,'independent complete actor plan');same({k:actor[k] for k in spec},spec,'actual actor association')
        need(set(actor)==set(spec)|{'request_file','stdin','prepared_inputs','returncode','actual_argv','stdout','stderr','validated'},'complete actor fields')
        same(actor['actual_argv'],argv,'actual argv');same(actor['returncode'],0,'actual rc');same(actor['validated'],True,'validated bool')
        raw={}
        for channel,name in (('request_file','request.json'),('stdin','stdin.bin'),('stdout','stdout.bin'),('stderr','stderr.bin')):
            filename=f'{index:02}-{name}';run_names.add(filename);row=actor[channel]
            need(set(row)=={'path','bytes','blob','identity'} and row['path']==str(RUN/filename),'raw path/fact association')
            raw[channel]=read(run/filename,(row['bytes'],row['blob']),mode=0o600 if original else 0o644,historical=row['identity'] if original else None)
        request_raw=canonical(request)+b'\n';need(raw['request_file']==request_raw,'whole original request');request_total+=len(request_raw)
        need(len(raw['stdin'])==907737 and raw['stdin']==canonical(decode(raw['stdin']))+b'\n','whole canonical stdin')
        envelope=decode(raw['stdin']);check_images(envelope);same(envelope['request'],request,'stdin request identity')
        result={**data['DEPENDENCY-BASE.json']['result_base'],'facts':facts[literal['manual_id']],
            'dependencies':{**data['DEPENDENCY-BASE.json']['base'],**literal['dependency_values']}}
        expected={**data['HEADERS.json']['by_mode'][str(index)],'result':result};wire=canonical(expected)+b'\n'
        need(len(wire)==9208 and len(expected['loaded_members'])==37,'manual whole W/loaded37')
        need((len(wire),blob(wire),hashlib.sha256(wire).hexdigest())==tuple(literal['expected_reply_framing'][k] for k in ('bytes','blob','sha256')),'manual framing equation')
        need(raw['stdout']==wire and raw['stderr']==b'','full raw W/stderr');stdout_total+=len(wire)
        roster=[dict(path=str(INSTALLED/name),bytes=size,blob=digest,identity=report['inputs'][str(INSTALLED/name)]['identity']) for name,(size,digest) in IMAGES.items()]
        same(actor['prepared_inputs'],roster,'all five prepared input facts')
    same(members(run)[0],run_names,'closed nine run files');need(request_total==1162 and stdout_total==18416,'whole raw totals')
    sources={r['id']:r['source_utf8'] for r in data['ORIGINAL-POSITIVES.json']['sources']};expected_files={}
    for row in data['INPUTS.json']['regular_files']:
        path=Path(row['path']);relative=path.relative_to(CASE).as_posix()
        raw=(sources[row['text_reference']['source_id']].encode() if row['kind']=='Source' else
             data['INPUTS.json']['provider_utf8'].encode() if row['kind']=='Core-provider' else canonical(literals[row['actor_reference']]['request'])+b'\n')
        need((len(raw),blob(raw))==(row['bytes'],row['blob']),'manual case literal')
        state=report['initial_case_state'][str(path)];same(state,dict(kind='file',**report['inputs'][str(path)]),'case reported input association')
        need(read(case/relative,(row['bytes'],row['blob']),mode=0o600 if original else 0o644,historical=state['identity'] if original else None)==raw,'exact case bytes')
        expected_files[relative]=raw
    expected_dirs={'.'}
    for name in expected_files:
        expected_dirs.update(p.as_posix() for p in Path(name).parents)
    actual_files,actual_dirs=members(case);same(actual_files,set(expected_files),'closed fourteen case files');same(actual_dirs,expected_dirs,'closed nine case directories')
    need(len(report['initial_case_state'])==23,'historical23-node namespace')
    for name in expected_dirs:
        old=CASE if name=='.' else CASE/name;current=case if name=='.' else case/name;row=report['initial_case_state'][str(old)]
        need(row['kind']=='directory','historical directory kind')
        same(sorted(p.name for p in current.iterdir()),row['names'],'case directory members')
        if original:
            info=current.lstat();same(identity(info),row['identity'],'original case directory identity');need(stat.S_IMODE(info.st_mode)==0o700,'original directory mode')
    prelaunch=ROOT/'.local/object-model-research/custody-stdin-Root-prelaunch-20261108-01.json' if original else evidence/'root-prelaunch.json'
    launch=decode(read(prelaunch,PRELAUNCH,mode=mode));same(launch['source_revision'],PRODUCER,'Root prelaunch source')
    same(launch['argv'],[str(ROOT/'.venv/bin/python'),'-I','-S','-B',*report['caller_argv']],'Root prelaunch argv')
    same([launch['cwd'],launch['environment'],launch['actors']],[str(ROOT),ENV,['P01/m0','P01/m1']],'Root prelaunch associations')
    for channel in ('stdout','stderr'):
        path=Path('/tmp/vive-custody-runner-live-launch-20261108-01.'+channel) if original else evidence/('parent.'+channel)
        need(read(path,(0,'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391'),mode=mode)==b'','parent original stream')
    return dict(status='saved-data-consistent',lookup='original-current-identities' if original else 'relocated-bytes-historical-identities',
        producer=PRODUCER,workers=2,worker_reported_queries=4,independent_inner_process_count=None,
        guards=7,stdin_bytes=1815474,request_bytes=request_total,stdout_bytes=stdout_total,stderr_bytes=0,
        limits='Saved data consistency only; no execution/runtime authentication, nested cancellation, OS/native/public authority or cost result.')


def main():
    parser=argparse.ArgumentParser(description=__doc__);choice=parser.add_mutually_exclusive_group(required=True)
    choice.add_argument('--original',action='store_true');choice.add_argument('--evidence',type=Path)
    args=parser.parse_args()
    try:result=inspect(None if args.original else args.evidence.absolute())
    except (OSError,ValueError,KeyError,TypeError,UnicodeError) as error:
        print(json.dumps(dict(status='refused',type=type(error).__name__,reason=str(error))),file=sys.stderr);return 1
    print(json.dumps(result,sort_keys=True));return 0


if __name__=='__main__':raise SystemExit(main())
