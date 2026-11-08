# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Inspect one retained eight-worker receipt using only saved bytes and stdlib."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import sys

REVISION = 'ae390f11f628b4d1bd6e902f6191ccd8c78ee85a'
PACKET = '6c07d8ae2befb3b9751acb82978f27c30764f22d'
PREFIX = 'surface/tests/context/scope-origins/captured/parser95df/positives/'
ROOT = '/home/shahzad/~~/vive'
CASE = Path('/tmp/vive-parser95df-positive-20261108-01')
RUN = Path('/tmp/vive-parser95df-positive-run-20261108-01')
PYTHON = ROOT+'/.venv/bin/python'
ACTORS = ('P01/m0','P02/m0','P03/m0','P04/m0','P01/m1','P02/m1','P03/m1','P04/m1')
GUARDS = ['initial','before-staging','before-first-worker',
          *[label+':'+str(i) for i in range(8) for label in ('before','after')], 'final','finally']
ENV = dict(PATH='/usr/sbin:/usr/bin:/bin', LC_ALL='C.UTF-8', TZ='UTC')


class SavedError(ValueError):
    pass


def need(value, reason):
    if not value:
        raise SavedError(reason)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def frame(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8')+b'\n'


def same(actual, expected, reason):
    need(frame(actual) == frame(expected), reason)


def strict(raw):
    def pairs(rows):
        result = {}
        for key,value in rows:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def refuse(_):
        raise SavedError('integer JSON required')
    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                      parse_float=refuse, parse_constant=refuse)


def identity(info):
    return [info.st_dev,info.st_ino,info.st_size,info.st_mtime_ns,info.st_ctime_ns,info.st_mode]


def read(path, ceiling, known=None):
    need(path == path.resolve(strict=True), 'noncanonical saved file')
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_size <= ceiling, 'saved file kind/budget')
        chunks=[]; total=0
        while chunk := os.read(fd, min(65536, ceiling+1-total)):
            chunks.append(chunk); total += len(chunk)
            need(total <= ceiling, 'saved file budget')
        need(identity(before) == identity(os.fstat(fd)) == identity(path.lstat()), 'saved file changed')
    finally:
        os.close(fd)
    raw = b''.join(chunks)
    need(len(raw) == before.st_size, 'saved short read')
    if known is not None:
        need([len(raw),blob(raw)] == list(known), 'saved byte object differs: '+path.name)
    return raw, identity(before)


def tree(path):
    result={}
    for node in [path,*sorted(path.rglob('*'))]:
        info=node.lstat()
        need(not node.is_symlink() and (stat.S_ISDIR(info.st_mode) or stat.S_ISREG(info.st_mode)), 'saved tree alias/special node')
        result[str(node.relative_to(path))] = (node,info)
    return result


def source_row(git, path, size, digest):
    return dict(git=git,path=path,bytes=size,blob=digest)


def inspect(evidence):
    original = evidence is None
    if original:
        manual=Path(__file__).resolve().parents[7]/PREFIX; run=RUN; case=CASE
        prelaunch=Path(ROOT)/'.local/object-model-research/parser95df-Root-prelaunch-20261108-01.json'
        parent=[Path('/tmp/vive-parser95df-positive-launch-20261108-01.'+c) for c in ('stdout','stderr')]
    else:
        evidence=evidence.resolve(strict=True)
        manual=evidence/'inputs/positives'; run=evidence/'run'; case=evidence/'case'
        prelaunch=evidence/'root-prelaunch.json'; parent=[evidence/('parent.'+c) for c in ('stdout','stderr')]
    manifest_raw,_=read(manual/'MANIFEST.json',1133,(1133,'dd831c35f40f615dda45b4826a40c45ad7c44016'))
    manifest=strict(manifest_raw); data={}
    for row in manifest['files']:
        raw,_=read(manual/row['path'],row['bytes'],(row['bytes'],row['blob']))
        data[row['path']]=strict(raw)
    need(len(data)==7, 'seven manual payloads')
    if not original:
        same(sorted(tree(manual)), sorted(['.',*[r['path'] for r in manifest['files']],'MANIFEST.json']), 'manual subtree membership')
    report_raw,_=read(run/'report.json',58643,(58643,'697fa9ff273cc954d952335396d4b33d16329151'))
    report=strict(report_raw)
    wanted=dict(schema='parser95df-eight-positive-controller/1', status='passed-eight-parser95df-positives',
        source_revision=REVISION, planned_workers=8, workers_completed=8, workers_validated=8,
        worker_reported_queries=16, source_checks_predicted=8, snapshot_invocations_predicted=16,
        child_attempts_predicted=16, independent_inner_process_count=None, ordinary_host_provider_pair=False,
        modes={str(m):dict(completed=4,validated=4,reported_queries=8) for m in (0,1)}, guards=GUARDS,
        failures=[], first_failure=None, live_stream_byte_cap=False,
        transport_scope='fixed trusted bootstrap16KiB emission and postcollection full-wire cap; no live hostile-stream memory ceiling',
        limits='Finite captured Source/bridge observations only; source-reported queries are not independent child telemetry. No generated Core/native admission, public custody, cost or general producer qualification.',
        parent_known_code_setup=['verified pure custody_observation','verified fixture Reader','verified Linux owned-process transport'])
    same({k:report[k] for k in wanted},wanted,'complete report summary/guards')
    expected_inputs=[source_row('9fbfa2b201777cf0fe14e3362458737677cad73a',PREFIX+'execution-selection.json',4661,'789f20eeea636b6e5b851d0fa2feb9869563254a'),
        source_row(PACKET,PREFIX+'MANIFEST.json',1133,'dd831c35f40f615dda45b4826a40c45ad7c44016'),
        *[source_row(PACKET,PREFIX+r['path'],r['bytes'],r['blob']) for r in manifest['files']],
        source_row('3137b7300f52f69458f502fbaa36168aa303bb16','surface/tests/context/scope-origins/captured/parser95df/approval.json',15882,'b986224d996956bfdb54d78f4b0e4f695f54675c'),
        source_row('fb8bf7aebac174bc1d93c6fa748238e9a820ce58','surface/tests/cross_layer/linux_processes.py',4686,'ac4b2db41d7bb290bc9c78144357560458f64e59'),
        source_row('9f0965290b976fcf078c164bea7a1db35812a1ff','surface/tests/cross_layer/process-smoke/approval.json',2076,'f3b1d26cf8ffc257fed68ca4a40b4d8d8edf37c7'),
        source_row('ca031fe06ea339c87f42d0643595a35b04a3d995',PREFIX+'reader.py',8051,'d06e3f47bef219997301d5ac1ef3bb699f1474a9'),
        source_row('2b1c6898e07a044fd93dc64ef34be2336d3194f0','surface/tools/custody_observation.py',10783,'f49cd696b80ec863b743909f67a93792ae993355')]
    same(report['inputs'],expected_inputs,'complete source input roster')
    raw,_=read(prelaunch,1057,(1057,'dc3c327b834395c6c7c6f04293eeddf73e2739dd')); launch=strict(raw)
    same(launch['argv'],[PYTHON,'-I','-S','-B',ROOT+'/'+PREFIX+'check.py','--root',ROOT,
        '--source-revision',REVISION,'--artifacts',str(RUN)],'prelaunch argv')
    same([launch['source_revision'],launch['known_code_binding'],launch['live_facts'],launch['source'],launch['cwd'],launch['worker_environment'],launch['actual_workers_before']],
        [REVISION,REVISION,'9fbfa2b201777cf0fe14e3362458737677cad73a',dict(bytes=28293,blob='009a75563dbc154410ab3f06afe4a98794707542'),ROOT,ENV,0],'prelaunch associations')
    for path in parent:
        raw,_=read(path,0); need(raw==b'', 'parent stream differs')

    rows=data['ACTORS.json']['actors']; same([r['id'] for r in rows],list(ACTORS),'actor inventory/order')
    manual_rows={r['id']:r for r in data['ORIGINAL-POSITIVES.json']['records']}
    sources={r['id']:r['source_utf8'] for r in data['ORIGINAL-POSITIVES.json']['sources']}
    expected_cases={};requests={}; rawfacts={}; total=0
    need(len(report['actors'])==8 and len(report['planned'])==8,'complete eight actor records')
    for i,row in enumerate(rows):
        same([row['index'],row['mode']],[i,i//4],'literal actor index/mode')
        request=row['request'];request_raw=frame(request);requests[row['id']]=request_raw
        known=row['expected_request_framing']
        same([len(request_raw),blob(request_raw),hashlib.sha256(request_raw).hexdigest()],
            [known['bytes'],known['blob'],known['sha256']],'complete request framing')
        deps=dict(data['DEPENDENCY-BASE.json']['base']);deps.update(row['dependency_values'])
        facts=manual_rows[row['manual_id']]['expected_facts']
        result=dict(data['DEPENDENCY-BASE.json']['result_base']);result.update(facts=facts,dependencies=deps)
        expected=dict(data['HEADERS.json']['by_mode'][str(row['mode'])]);expected['result']=result
        wire=frame(expected);known=row['expected_reply_framing']
        same([len(wire),blob(wire),hashlib.sha256(wire).hexdigest()],
            [known['bytes'],known['blob'],known['sha256']],'manual complete W framing')
        need(len(wire)<=16384 and wire.count(b'\n')==1,'complete W budget/frame')
        spec=dict(index=i,id=row['id'],mode=row['mode'],request=request,request_path=row['request_path'],
            argv=[PYTHON,*row['launch_template']['fixed_tail']],cwd=ROOT,environment=ENV,timeout=600)
        same(report['planned'][i],spec,'complete planned actor')
        actor=dict(spec,outcome='completed',validated=True,returncode=0,actual_stdout_bytes=len(wire),
            actual_stdout_blob=blob(wire),actual_stdout_sha256=hashlib.sha256(wire).hexdigest(),
            canonical_bootstrap_match=True,facts_blob=blob(frame(facts)[:-1]))
        same(report['actors'][i],actor,'complete actual actor/hash/count association')
        for channel,wanted_raw in [('stdout',wire),('stderr',b'')]:
            rel='workers/'+str(i).zfill(2)+'/'+channel+'.bin'
            actual,ident=read(run/rel,16384)
            need(actual==wanted_raw,'complete raw '+row['id']+'/'+channel+' differs')
            if channel=='stdout':same(strict(actual),expected,'complete typed W/manual facts');total+=len(actual)
            rawfacts[str(RUN/rel)]=(wanted_raw,ident)
    need(total==73166,'eight complete raw stdout byte total')
    run_nodes=tree(run);run_files={k for k,(_,s) in run_nodes.items() if stat.S_ISREG(s.st_mode)}
    same(sorted(run_files),sorted(['report.json',*[str(Path(p).relative_to(RUN)) for p in rawfacts]]),'exact run17files')
    same(sorted(run_nodes),sorted(['.','workers',*[f'workers/{i:02}' for i in range(8)],*run_files]),'run tree membership')

    inputs=data['INPUTS.json']['regular_files'];need(len(inputs)==14,'fourteen case inputs')
    for row in inputs:
        if row['kind']=='Source':raw=sources[row['text_reference']['source_id']].encode('utf-8')
        elif row['kind']=='Core-provider':raw=data['INPUTS.json']['provider_utf8'].encode('utf-8')
        else:raw=requests[row['actor_reference']]
        same([len(raw),blob(raw)],[row['bytes'],row['blob']],'independent case input bytes')
        expected_cases[str(Path(row['path']).relative_to(CASE))]=raw
    dirs={'.'}
    for name in expected_cases:dirs.update(str(p) for p in Path(name).parents)
    expected_nodes=set(expected_cases)|dirs;need(len(expected_nodes)==23 and len(dirs)==9,'case node roster')
    same(report['initial_case_state'],report['final_case_state'],'historical case states differ')
    state=report['initial_case_state'];same(sorted(state),sorted(str(CASE/p) for p in expected_nodes),'historical23node roster')
    case_nodes=tree(case);same(sorted(case_nodes),sorted(expected_nodes),'copied/original case membership')
    for rel in sorted(expected_nodes):
        row=state[str(CASE/rel)];ident=row['identity']
        need(type(ident) is list and len(ident)==6 and all(type(n) is int for n in ident),'historical identity shape')
        if rel in dirs:
            names=sorted(Path(p).name for p in expected_nodes if p!='.' and str(Path(p).parent)==rel)
            same(sorted(row),sorted(['kind','identity','names']),'historical directory fields')
            same([row['kind'],row['names']],['directory',names],'historical directory names')
            need(stat.S_ISDIR(ident[5]) and stat.S_IMODE(ident[5])==0o700,'historical directory mode')
            if original:same(identity(case_nodes[rel][1]),ident,'original directory identity')
        else:
            same(sorted(row),sorted(['kind','identity','bytes','blob']),'historical file fields')
            raw=expected_cases[rel];same([row['kind'],row['bytes'],row['blob']],['file',len(raw),blob(raw)],'historical file facts')
            need(stat.S_ISREG(ident[5]) and stat.S_IMODE(ident[5])==0o600,'historical case mode')
            actual,current=read(case/rel,len(raw));need(actual==raw,'case bytes differ: '+rel)
            if original:same(current,ident,'original case file identity')
            rawfacts[str(CASE/rel)]=(raw,current)
    expected_paths=[r['path'] for r in inputs]+[str(RUN/f'workers/{i:02}'/(c+'.bin')) for i in range(8) for c in ('stdout','stderr')]
    same([r['path'] for r in report['files']],expected_paths,'complete30file record order')
    for row in report['files']:
        same(sorted(row),sorted(['path','bytes','blob','identity']),'file record fields')
        raw,current=rawfacts[row['path']]
        same([row['bytes'],row['blob']],[len(raw),blob(raw)],'file record byte association')
        need(type(row['identity']) is list and len(row['identity'])==6 and all(type(n) is int for n in row['identity'])
             and stat.S_ISREG(row['identity'][5]) and stat.S_IMODE(row['identity'][5])==0o600,'historical regular-file identity')
        if row['path'].startswith(str(CASE)+'/'):same(row['identity'],state[row['path']]['identity'],'case/report file identity association')
        if original:same(current,row['identity'],'original recorded file identity')
    return dict(status='passed-saved-parser95df-positives',source_revision=REVISION,actors=8,guards=21,
        worker_reported_queries=16,independent_inner_process_count=None,worker_stdout_bytes=total,
        case_files=14,historical_case_nodes=23,reported_files=30,selected_critical_files=42,
        identity_scope='current original identities checked' if original else 'saved copies; original identities/modes are historical only',
        producer_report_blob=blob(report_raw),target_imports=0,replayed_workers_queries=0)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--original',action='store_true');mode.add_argument('--evidence',type=Path)
    args=parser.parse_args()
    print(json.dumps(inspect(args.evidence),indent=2))


if __name__=='__main__':
    try:main()
    except (SavedError,OSError,ValueError,UnicodeError,RecursionError,KeyError,TypeError) as error:
        print(json.dumps(dict(status='failed-saved-inspection',type=type(error).__name__,reason=str(error))),file=sys.stderr)
        raise SystemExit(1)
