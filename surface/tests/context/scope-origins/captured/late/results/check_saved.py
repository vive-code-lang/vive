# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""UNRUN independent saved consistency check; no retained code is imported."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import sys

sys.dont_write_bytecode = True
ORIGIN = Path('/home/shahzad/~~/vive')
RUN = ORIGIN / '.local/object-model-research/late-origin-workers-01'
PRODUCER = '4144369567d86bcba933e85335b396d59c3e9bf8'
REPORT = (266246, '6cd3030cbece9e7158473c4f664e0b6b35d5353b')
PUBLIC = 'surface/tests/context/scope-origins/captured/'
LATE = PUBLIC + 'late/'
PACKET = '48600144e9b8a93262714b1bdd272506c50aeb72'
BOUND = 'eb07e1acc14156bd2f3ab28f0af7ae3f98938c0d'
# Independently selected source objects, not learned from offered report.inputs.
PINS = [
 ('19f27f049689e1459086709d4dcdb59002ba8770', LATE+'execution-selection.json',12148,'f1cdc8099ae81ae4fec81b4ce41682c6c376efaa'),
 (PACKET,LATE+'ACTORS.json',36604,'d8d7340eb0746f4eb71419de23d3218461431c7e'),
 (PACKET,LATE+'INPUTS.json',23495,'7cec0d5ea6681ec0f5d2f40e14fff7785cfdfd80'),
 (PACKET,LATE+'COUNTS.json',2927,'c280c535ead976dbc96355bef0d57d4ad7291747'),
 (PACKET,LATE+'HEALTHY-W.json',144856,'e8e5cb70ca75da611630ff0aa549924e32e67b0c'),
 (PACKET,LATE+'FAULT-W.json',31548,'fa942f724251574f15e9dfc1ef7c7cda78928800'),
 ('adf083d78d52d6df2dd0bbe934bcbe1a87992933',LATE+'identities.json',4787,'d2044cf836ca4e916c559d4577c623460d38fc6b'),
 (BOUND,LATE+'BOUND-FAULT-W.json',31771,'9bc44b71aeb6b1ef96a42b8a1603088183ba8f71'),
 (BOUND,LATE+'POSTSTATES.md',2817,'834358d7d31933655bcdda279d5848f4f8ec9835'),
 ('91018afd83d47c70610454e6e961c6d5bd267aed',PUBLIC+'runtime-selection.json',4857,'e075bb250e9d4d690d1dba2461a3d4c7704c2039'),
 ('a7e6ffbc04989381679a97922c1a4c978e97e2c4',LATE+'encoding-selection.json',3862,'a6e015c3a5f34eba5d35c6f2e0489f0ec7e2a28a'),
 ('210abbe0369c85bc5d4db0446754f797e4a934df',LATE+'receiver.py',7472,'f422ac7dbf6c9a94d6e526332d0c8dd1eb7dae08'),
 ('cac427124d108c63186d4c3981f0f89092243b56',PUBLIC+'installation.py',7224,'0ff601574828a3aaf14887a51ef868c205c5826f'),
 ('6820f6da157d391c3da61af20225a47201ce7dde',LATE+'installation.py',11014,'7b11298a432227a83a6a804bc00845c4c7dede69'),
 ('23c9f66b4237e64ac6c9a5e656c83f2f555ab9bb',LATE+'approvals/N06-source-bytes.json',16164,'2f1c8231835db699b4eeb24241303c20e1f0a5b9'),
 ('ea37915d1f62213984a6351b60bbc68a02293a6b',LATE+'approvals/N07-import-retarget.json',16170,'1f2749101c30a889f1100f75e1482390ee19a282'),
 ('c99a6667a9d8578034ad5f06dc14fe30e5b75cf7',LATE+'approvals/N09-late-module-loader.json',16171,'af9b60a8ab037a2a7b43f7dedb329febe9f1ea02'),
 ('824651e44e1d30840dcf0558b7e134f5ab7f5302',LATE+'approvals/N10-late-single-owner.json',16169,'7e248717924d1749e68b3f416e0040775bc92fdd'),
 ('9f0965290b976fcf078c164bea7a1db35812a1ff','surface/tests/cross_layer/process-smoke/approval.json',2076,'f3b1d26cf8ffc257fed68ca4a40b4d8d8edf37c7'),
 ('fb8bf7aebac174bc1d93c6fa748238e9a820ce58','surface/tests/cross_layer/linux_processes.py',4686,'ac4b2db41d7bb290bc9c78144357560458f64e59')]


def need(value, reason):
    if not value:
        raise ValueError(reason)


def wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8') + b'\n'


def same(actual, expected, reason):
    need(type(actual) is type(expected) and wire(actual) == wire(expected), reason)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def pairs(rows):
    result = {}
    for key, value in rows:
        need(key not in result, 'duplicate JSON key')
        result[key] = value
    return result


def rejected_number(_):
    raise ValueError('non-integer JSON number')


def decode(raw):
    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                      parse_float=rejected_number, parse_constant=rejected_number)


def identity(info):
    return [info.st_dev,info.st_ino,info.st_size,info.st_mtime_ns,info.st_ctime_ns,info.st_mode]


def read(path):
    path = Path(path)
    need(path.is_absolute() and path == path.resolve(strict=True), 'noncanonical file')
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW),'rb') as stream:
        first = os.fstat(stream.fileno())
        need(stat.S_ISREG(first.st_mode), 'nonregular selected file')
        raw = stream.read()
        same(identity(first),identity(os.fstat(stream.fileno())), 'file changed while read')
    same(identity(first),identity(path.lstat()), 'file replaced while read')
    return raw, identity(first)


def content(raw, size, digest, reason):
    need(type(size) is int and len(raw) == size and blob(raw) == digest, reason)


def row_identity(row):
    ids = row['identity']
    need(type(ids) is list and len(ids)==6 and all(type(n) is int and n>=0 for n in ids), 'identity6 types')
    return ids


def state_transition(before, after, actor, inputs):
    same(sorted(before), sorted(after), 'case node membership changed')
    allowed = set(); base = actor['root']
    if actor['kind']=='fault' and actor['control']=='N06-source-bytes':
        key=base+'/pair/source.vive'; allowed.add(key); a,b=before[key],after[key]
        for row, expected in ((a,inputs['source_pre']),(b,inputs['source_post_N06'])):
            same({k:row[k] for k in ('bytes','blob')},expected,'N06 exact source postimage')
            same(row['kind'],'file','N06 kind')
        same([a['identity'][i] for i in (0,1,5)],[b['identity'][i] for i in (0,1,5)],'N06 inode/mode preservation')
    if actor['kind']=='fault' and actor['control']=='N07-import-retarget':
        alias=base+'/providers/selected.vive'; directory=base+'/providers'; allowed.update((alias,directory))
        a,b=before[alias],after[alias]
        for row,target in ((a,'A.vive'),(b,'B.vive')):
            same({k:row[k] for k in ('kind','target','canonical')},dict(kind='symlink',target=target,canonical=base+'/providers/'+target),'N07 selected referent')
            need(row['identity'][2]==6 and row['identity'][5]==stat.S_IFLNK|0o777,'N07 symlink size/mode')
        need(a['identity'][0]==b['identity'][0] and a['identity'][1]!=b['identity'][1], 'N07 replacement inode')
        a,b=before[directory],after[directory]
        same(a['names'],['A.vive','B.vive','reader.vive','selected.vive'],'N07 directory initial names')
        same(b['names'],a['names'],'N07 temporary residue')
        same(a['kind'],'directory','N07 directory kind'); same(b['kind'],a['kind'],'N07 final directory kind')
        same([a['identity'][i] for i in (0,1,5)],[b['identity'][i] for i in (0,1,5)],'N07 directory preservation')
    for key in before:
        if key not in allowed:
            same(after[key],before[key],'unexpected filesystem transition: '+key)


def main(args):
    sources={}; ledger=[]
    for revision,path,size,digest in PINS:
        raw,_=read(args.sources/path); content(raw,size,digest,'selected source bytes: '+path)
        sources[path]=raw; ledger.append(dict(git=revision,path=path,bytes=size,blob=digest))
    selection=decode(sources[LATE+'execution-selection.json'])
    manual=decode(sources[LATE+'ACTORS.json'])['actors']; inputs=decode(sources[LATE+'INPUTS.json'])
    healthy={r['pair']:r for r in decode(sources[LATE+'HEALTHY-W.json'])['records']}
    fault={r['pair']:r for r in decode(sources[LATE+'BOUND-FAULT-W.json'])['records']}
    raw,_=read(args.run/'report.json'); content(raw,*REPORT,'externally selected actual report')
    report=decode(raw); same(report['inputs'],ledger,'complete selected source ledger')
    same(report['schema'],'late-origin-sixteen-controller/1','report schema')
    same(report['source_revision'],PRODUCER,'producing revision')
    same(report['status'],'passed-sixteen-late-origin-workers','completed status')
    same(report['failures'],[],'producer failures'); same(report['first_failure'],None,'first producer failure')
    same([report[k] for k in ('workers_completed','workers_validated','healthy','fault','healthy_reported_queries','predicted_snapshot_invocations','predicted_child_attempts','independent_inner_process_count')],[16,16,8,8,16,32,32,None],'count/observation boundary')
    same(report['modes'],{str(m):dict(completed=8,validated=8,healthy=4,fault=4,healthy_reported_queries=8) for m in (0,1)},'per-mode totals')
    same(report['guards'],['initial','before-staging','before-first-worker']+[x for i in range(16) for x in ('before:'+str(i),'after:'+str(i))]+['final','finally'],'37 ordered guards')
    same(report['controller_python'],dict(logical=selection['interpreter']['invocation'],canonical=selection['interpreter']['canonical'],logical_identity=selection['interpreter']['logical_identity']),'controller interpreter association')
    need(len(report['actors'])==len(report['planned'])==len(manual)==16,'sixteen complete actors')
    current=dict(report['initial_case_state']); roots=[Path(r['root']) for r in inputs['roots']]
    expected_paths=set(); regular_initial={}
    for root in inputs['roots']:
        base=root['root']; nodes={base,*(base+'/'+n for n in ('pair','providers','requests'))}
        for row in root['initial']+root['request_files']:
            key=row['path']; nodes.add(key); actual=current[key]
            if row.get('kind')=='symlink':
                same([actual[k] for k in ('kind','target','canonical')],['symlink',row['target'],row['canonical']],'initial alias')
            else:
                same([actual[k] for k in ('kind','bytes','blob')],['file',row['bytes'],row['blob']],'initial manual input')
                need(row_identity(actual)[5]==stat.S_IFREG|0o600,'initial file mode'); regular_initial[key]=actual
        for key in (base,base+'/pair',base+'/providers',base+'/requests'):
            need(current[key]['kind']=='directory' and row_identity(current[key])[5]==stat.S_IFDIR|0o700,'owned directory mode')
            same(current[key]['names'],sorted(Path(p).name for p in nodes if str(Path(p).parent)==key),'initial directory names')
        expected_paths.update(nodes)
    same(sorted(current),sorted(expected_paths),'70-node initial case closure'); need(len(current)==70,'initial node count')
    expected_files=set(regular_initial); observed_queries=0
    for i,(authored,actual,planned) in enumerate(zip(manual,report['actors'],report['planned'])):
        expected={k:authored[k] for k in ('argv','control','cwd','environment','id','index','kind','mode','pair','request','request_path','root')}
        expected['argv']=list(expected['argv']); expected['timeout']=authored['timeout_seconds']
        if authored['kind']=='fault':
            directory=selection['installations'][authored['control']]['directory']
            for slot,name in zip(authored['unbound_argv_indices'],('captured_loader.py','profile.json','bundle.json')):
                same(expected['argv'][slot],None,'unbound original argv slot'); expected['argv'][slot]=directory+'/'+name
        same(planned,expected,'complete immutable actor plan'); same({k:actual[k] for k in expected},expected,'actual actor association')
        same(actual['outcome'],'completed','completed command'); same(actual['validated'],True,'producer validation'); same(actual['returncode'],0,'worker exit')
        base=authored['root']; before={k:v for k,v in current.items() if Path(k).is_relative_to(base)}
        same(actual['case_before'],before,'sequential filesystem before association')
        after=actual['case_after']; state_transition(before,after,authored,inputs); current.update(after)
        request=wire(authored['request']); content(request,authored['request_bytes'],authored['request_blob'],'literal request wire')
        item=(healthy if authored['kind']=='healthy' else fault)[authored['pair']]
        expected_wire=wire(item['W']); content(expected_wire,item['wire_bytes'],item['wire_blob'],'primary complete W wire')
        output,_=read(args.run/'workers'/f'{i:02}'/'stdout.bin'); error,_=read(args.run/'workers'/f'{i:02}'/'stderr.bin')
        need(type(output) is bytes and output==expected_wire and output.endswith(b'\n') and output.count(b'\n')==1 and len(output)<=16384,'complete literal W/framing/cap')
        same(decode(output),item['W'],'strict typed full W'); need(error==b'','empty worker stderr')
        same(item['W']['configured_members'],43,'configured members'); need(type(item['W']['loaded_members']) is list and len(item['W']['loaded_members'])==37,'loaded members')
        if authored['kind']=='healthy':
            same(item['request'],authored['request'],'healthy manual request'); facts=item['W']['result']['facts']
            same(actual['facts_blob'],blob(wire(facts)[:-1]),'full healthy facts association')
            count=item['W']['result']['dependencies']['query']['checked_queries']; same(count,2,'reported healthy queries'); observed_queries+=count
        else:
            need('facts_blob' not in actual and 'facts' not in item['W']['result'],'fault has no facts')
        for channel in ('stdout','stderr'):
            expected_files.add(str(RUN/'workers'/f'{i:02}'/(channel+'.bin')))
    same(observed_queries,16,'reported query sum'); same(current,report['final_case_state'],'final state chain'); same(current,report['last_observed_case_state'],'last observed final state')
    rows=report['files']; need(len(rows)==68 and len({r['path'] for r in rows})==68,'68 unique creation/stream records')
    same(sorted(r['path'] for r in rows),sorted(expected_files),'complete file record closure')
    for row in rows:
        key=row['path']; row_identity(row)
        if key in regular_initial:
            same(row,{k:regular_initial[key][k] for k in ('bytes','blob','identity')}|{'path':key},'historical creation identity, not final N06')
        else:
            relative=Path(key).relative_to(RUN); data,ids=read(args.run/relative)
            content(data,row['bytes'],row['blob'],'raw stream record'); same(ids[5],row['identity'][5],'stream mode')
            if args.live: same(ids,row['identity'],'original stream identity')
    run_files=[]; run_dirs=[]
    for path in args.run.rglob('*'):
        info=path.lstat(); need(not path.is_symlink(),'unexpected run symlink')
        relative=path.relative_to(args.run).as_posix()
        if stat.S_ISREG(info.st_mode): run_files.append(relative)
        elif stat.S_ISDIR(info.st_mode): run_dirs.append(relative)
        else: raise ValueError('unexpected run special file')
    same(sorted(run_files),['report.json']+sorted('workers/'+f'{i:02}'+'/'+c+'.bin' for i in range(16) for c in ('stdout','stderr')),'exact run file inventory')
    same(sorted(run_dirs),['workers']+['workers/'+f'{i:02}' for i in range(16)],'exact run directory inventory')
    for key,row in current.items():
        ids=row_identity(row); path=Path(key) if args.live else args.case_copies/Path(key).relative_to(next(r for r in roots if Path(key).is_relative_to(r)).parent)
        if not args.live and row['kind']!='file': continue
        if row['kind']=='file':
            data,now=read(path); content(data,row['bytes'],row['blob'],'current/final input bytes'); same(now[5],ids[5],'final input mode')
        elif row['kind']=='symlink':
            now=identity(path.lstat()); need(stat.S_ISLNK(now[5]),'actual alias kind')
            same(os.readlink(path),row['target'],'actual alias target'); same(str(path.resolve(strict=True)),row['canonical'],'actual alias referent')
        else:
            now=identity(path.lstat()); need(path==path.resolve(strict=True) and stat.S_ISDIR(now[5]),'actual directory kind')
            same(sorted(p.name for p in path.iterdir()),row['names'],'actual directory/no residue')
        if args.live: same(now,ids,'current original final identity')
    if not args.live:
        aliases=decode(read(args.aliases)[0]); same(aliases,{k:v for k,v in current.items() if v['kind']=='symlink'},'explicit saved final alias records, no recreated inode claim')
        copied=[]
        for path in args.case_copies.rglob('*'):
            info=path.lstat(); need(not path.is_symlink(),'unexpected restored alias')
            if stat.S_ISREG(info.st_mode): copied.append(str(path.relative_to(args.case_copies)))
            else: need(stat.S_ISDIR(info.st_mode),'unexpected restored special file')
        same(sorted(copied),sorted(str(Path(k).relative_to(Path(k).parents[2])) for k,v in current.items() if v['kind']=='file'),'restored input inventory')
    for path in (args.parent_stdout,args.parent_stderr):
        need(read(path)[0]==b'','parent complete stdout/stderr')
    return dict(schema='independent-late-origin-saved-review/1',status='passed-saved-consistency',producer=PRODUCER,
                report_bytes=REPORT[0],report_blob=REPORT[1],workers=16,healthy=8,fault=8,raw_streams=32,
                guards=37,reported_queries=16,predicted_attempts=32,independent_inner_process_count=None,
                filesystem_nodes=70,creation_regular_files=36,reported_files=68,original_identities_checked=args.live,
                limits='Saved consistency and explicit current file checks only; not execution authentication, in-memory mutation telemetry, native proof, public fact authority or cost evidence.')


if __name__=='__main__':
    def audit(event, values):
        need(not (event.startswith(('subprocess.','socket.','ctypes.','os.exec','os.spawn')) or event in ('os.system','os.fork','os.forkpty')), 'effect forbidden in saved reader')
        if event=='import':
            need(not (values[0]=='surface' or values[0].startswith('surface.')),'Surface import forbidden')
    sys.addaudithook(audit)
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('run','sources','parent-stdout','parent-stderr'):
        parser.add_argument('--'+name,type=Path,required=True)
    mode=parser.add_mutually_exclusive_group(required=True); mode.add_argument('--live',action='store_true'); mode.add_argument('--case-copies',type=Path)
    parser.add_argument('--aliases',type=Path)
    args=parser.parse_args(); need(args.live or args.aliases is not None,'restored final alias data required')
    print(json.dumps(main(args),sort_keys=True,allow_nan=False))
