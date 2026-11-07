"""Bounded E05 body controls; each case executes in a fresh process."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
from types import SimpleNamespace

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
PUBLIC = 'surface/authoring/resources/maintenance/'
CONTROLS = PUBLIC+'controls.json'
FIXTURES = 'surface/tests/context/focused-edits/'
CASE = 'E05-retained-helper-error-zero'
IDS = [prefix+suffix for prefix in ('S-', 'C-') for suffix in
       ('correct','alternative-CRLF-comments','wrong-policy','consuming','escape',
        'wrong-target','caller-escape','provider-escape','invalid-body')]
HOST = ['H-provider-changed','H-caller-changed','H-fence','H-parameters']


def need(value, message):
    if not value: raise ValueError(message)


def same(a, b, message):
    need(json.dumps(a,sort_keys=True,allow_nan=False) == json.dumps(b,sort_keys=True,allow_nan=False), message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def git(*args):
    done = subprocess.run(['git',*args],cwd=ROOT,capture_output=True,timeout=60)
    need(done.returncode == 0 and done.stderr == b'', 'read-only Git failure')
    return done.stdout


def guard(args):
    need(git('rev-parse','HEAD').decode().strip() == args.source_revision, 'producing HEAD changed')
    need(git('status','--porcelain','--untracked-files=normal') == b'', 'dirty producing checkout')


def load(path, name, pin):
    # Bootstrap only; child uses current prepare.load for body/edit helpers.
    path = ROOT/path; raw = path.read_bytes()
    need(path.resolve() == path and name not in sys.modules, 'redirected/reused bootstrap')
    need(raw == git('show',pin+':'+path.relative_to(ROOT).as_posix()), 'bootstrap differs from producing Git')
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location(name,path))
    sys.modules[name] = module
    exec(compile(raw,str(path),'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__)
    return module


def write(path, raw, mode=0o640):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as stream: stream.write(raw)
    path.chmod(mode)


def file_record(path):
    a=path.lstat(); raw=path.read_bytes(); b=path.lstat()
    fields=lambda s:[s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode,s.st_uid,s.st_nlink]
    need(path.resolve() == path and stat.S_ISREG(a.st_mode) and a.st_nlink == 1,'unsafe case file')
    same(fields(a),fields(b),'case file changed while reading')
    return dict(path=str(path),bytes=len(raw),blob=blob(raw),identity=fields(a))


def packet(args):
    raw=git('show',args.controls_git+':'+CONTROLS)
    # Independent source pin selected by Root; offered run output never chooses answers.
    value=json.loads(raw)
    need(value['schema']=='independent-E05-body-publication-controls/1','wrong control contract')
    same([r['id'] for r in value['rows']],IDS,'body rows missing/reordered')
    same([r['id'] for r in value['host_only_controls']],HOST,'host controls missing/reordered')
    return raw,value


def run_case(args, raw_packet, oracle):
    case_dir=args.output/args._case
    need(case_dir.resolve()==case_dir and case_dir.is_relative_to(ROOT/'.local') and not case_dir.exists(),
         'fresh canonical owned case required')
    case_dir.mkdir(mode=0o700)
    report=dict(schema='E05-body-control-case/1',id=args._case,mode='optimized' if sys.flags.optimize else 'normal',
                status='running',first_failure=None,model_requests=0,controls_git=args.controls_git,
                controls_blob=blob(raw_packet),source_revision=args.source_revision)
    def save():
        temp=case_dir/'result.next.json'; temp.write_text(json.dumps(report,indent=2)+'\n'); temp.replace(case_dir/'result.json')
    save(); c=None
    try:
        guard(args)
        body_row=next((r for r in oracle['rows'] if r['id']==args._case),None)
        host_row=next((r for r in oracle['host_only_controls'] if r['id']==args._case),None)
        need((body_row is None)!=(host_row is None),'unknown/ambiguous case')
        language=body_row['language'] if body_row else 'surface'
        report.update(kind='body' if body_row else 'host',language=language,
                      literal=body_row if body_row else host_row); save()
        inventory_pin='883c45a7edcd1c9130f96296528a78725d10c8a4' if language=='surface' else 'c3536d893cb593494159e5b76d5b5329f6f5a9f2'
        inventory_path=FIXTURES+('runtime-plan.json' if language=='surface' else 'core-controls/materialized.json')
        inventory=json.loads(git('show',inventory_pin+':'+inventory_path))
        rows=inventory['Source_units' if language=='surface' else 'units']
        matches=[r for r in rows if r['case']==CASE and r['edition' if language=='surface' else 'kind']=='before']
        need(len(matches)==1,'independent before inventory missing')
        original=args.runtime_root/('Source' if language=='surface' else 'Core')/CASE/'before.vive'
        baseline=original.read_bytes(); same([len(baseline),blob(baseline)],[matches[0]['bytes'],matches[0]['blob']],
                                           'saved baseline differs from frozen before')
        same(blob(baseline),oracle['basis']['Source_before_blob' if language=='surface' else 'Core_before_blob'],
             'control packet before basis differs')
        provider=git('show','7a9aa1b858579e54110695b1252e3bf868365551:surface/tests/resources/count-iteration/preserved/provider.vive')
        same(blob(provider),oracle['basis']['provider_blob'],'wrong independent provider')
        work=case_dir/'work'; candidate=work/'client.vive'; declaring=work/'provider.vive'; sibling=work/'sibling.keep'
        # Ordinary Receiver.regular requires staged source/provider mode0644.
        # Diagnostic receipts retain their separate private mode0640.
        write(candidate,baseline,0o644); write(declaring,provider,0o644)
        write(sibling,b'unchanged sibling\x00\xff\r\n')
        original_files={p.name:file_record(p) for p in (candidate,declaring,sibling)}
        report.update(original_input=file_record(original),before=original_files); save()
        prep=load(PUBLIC+'prepare.py','_body_case_prepare',args.source_revision)
        prepare_args=SimpleNamespace(source_revision=args.source_revision,lake=str(args.lake),
            build_report=args.build_report,candidate=candidate,candidate_snapshot=case_dir/'before-snapshot.json',
            language=language,profile='e05',artifacts=case_dir/'grade')
        write(prepare_args.candidate_snapshot,(json.dumps(original_files['client.vive'])+'\n').encode())
        c=prep.prepare(prepare_args)
        body=prep.load(ROOT/PUBLIC/'body.py','_body_case_publication',args.source_revision)
        c.body_edit=prep.load(ROOT/'surface/tools/edit.py','_body_case_edit',args.source_revision)
        c.body_inspector=ROOT/PUBLIC/'BodyBoundary.lean'
        c.r.bind(args.source_revision,PUBLIC+'body_controls.py')
        c.r.bind(args.source_revision,CONTROLS)
        # Original literal pin and producing checkout's control file must agree.
        need((ROOT/CONTROLS).read_bytes()==raw_packet,'current literal packet differs from selected frozen pin')
        snapshot=c.grader.snapshot_candidate(candidate)

        def preserve(before, changed=False):
            for name, expected in before.items():
                if not (changed and name=='client.vive'):
                    same(file_record(work/name),expected,'unchanged workspace file differs: '+name)
            allowed=set(before)
            if language=='core' and (work/'body-proposed.vive').exists(): allowed.add('body-proposed.vive')
            same(sorted(p.name for p in work.iterdir()),sorted(allowed),'unexpected sibling product')

        if host_row:
            if args._case in ('H-provider-changed','H-caller-changed'):
                target=declaring if args._case=='H-provider-changed' else candidate
                changed=provider+b'\n' if target==declaring else baseline.replace(b'  total:Total := 0;\n',b'  total:Total := 1;\n',1)
                need(changed!=target.read_bytes(),'host mutation ineffective')
                target.write_bytes(changed)
                report['changed_witness']=dict(before=original_files[target.name],after=file_record(target))
                write(case_dir/'changed-bytes.bin',changed); save()
                poisoned={p.name:file_record(p) for p in (candidate,declaring,sibling)}
                try:
                    body.publish_prepared(c,language,candidate,b'{ return Err(0); }',snapshot)
                except ValueError as error:
                    same(str(error),'not fixed typed Reader' if target==declaring else 'before snapshot stale',
                         'wrong host preflight refusal cause')
                    report['host_refusal']=dict(type=type(error).__name__,message=str(error))
                else: raise ValueError('host stale mutation accepted')
                preserve(poisoned)
            elif args._case=='H-fence':
                positive=host_row['positive'].encode(); negative=host_row['negative'].encode()
                write(case_dir/'positive-reply.bin',positive); write(case_dir/'negative-reply.bin',negative)
                result,separator=body.response_body(positive,'surface')
                need(result==b'{ return Err(0); }\n' and separator==b'','outer fence changed body bytes')
                try: body.response_body(negative,'surface')
                except body.Refused as error:
                    same([error.stage,error.detail],['response-form',{'reason':'incomplete outer fence'}],'wrong fence refusal')
                    report['host_refusal']=dict(stage=error.stage,detail=error.detail)
                else: raise ValueError('incomplete fence accepted')
                preserve(original_files)
            else:
                offered=dict(target='run',header='replacement',provider='replacement.vive',body='{ return Err(0); }')
                write(case_dir/'offered-envelope.json',(json.dumps(offered)+'\n').encode())
                try: body.publish_prepared(c,language,candidate,offered,snapshot)
                except body.Refused as error:
                    same([error.stage,error.detail],['response-form',{'reason':'language/bytes/limit'}],'wrong parameter refusal')
                    report['host_refusal']=dict(stage=error.stage,detail=error.detail)
                else: raise ValueError('untrusted response envelope accepted')
                preserve(original_files)
            need(c.r.data['commands']==[] and c.r.data.get('observations',[])==[] and c.r.owned==[],
                 'host control launched a target')
            report['verdict']='passed-host-control'
        else:
            raw_reply=body_row['body'].encode('utf-8')
            write(case_dir/'literal-reply.bin',raw_reply); report['raw_reply']=file_record(case_dir/'literal-reply.bin'); save()
            try:
                published=body.publish_prepared(c,language,candidate,raw_reply,snapshot)
            except body.Refused as error:
                same(body_row['publication'],'refused-no-write','valid body publication refused')
                same(error.stage,body_row['stage'],'wrong publication refusal stage')
                report['publication_refusal']=dict(stage=error.stage,detail=error.detail)
                if language=='surface': same(error.detail['diagnostic']['code'],body_row['code'],'wrong Source diagnostic')
                elif error.stage=='Core-body-scope':
                    need(error.detail['diagnostic'].startswith('E_BODY_SCOPE: '),'not actual scope refusal')
                    same([r['label'] for r in c.r.data['commands']],['body-boundary'],'Core loaded imports before scope refusal')
                else:
                    diagnostic=error.detail['diagnostic']
                    need(('relay' in diagnostic and "'h' is not definitely live" in diagnostic)
                         if args._case=='C-consuming' else 'nonexistent_instruction' in diagnostic,
                         'wrong ordinary Core refusal cause')
                    same([(r['label'],r['returncode']) for r in c.r.data['commands']],
                         [('body-boundary',0),('body-Core-check',1)],'wrong Core structure/admission order')
                preserve(original_files)
                need(c.r.data.get('observations',[])==[] and c.r.owned==[],'publication refusal reached runtime')
                report['verdict']='refused-no-write'
            else:
                same(body_row['publication'],'applied','scope-invalid body published')
                preserve(original_files,changed=True)
                grade=c.grader.grade_prepared(c,language,candidate,published)
                same(grade['status'],body_row['grade'],'wrong general-grader result')
                same(c.grader.snapshot_candidate(candidate),published,'grading changed published source')
                preserve(original_files,changed=True)
                if body_row['grade']=='accepted-finite-E05-candidate':
                    same([r['backend'] for r in grade['observations']],['Reference']*3+['native']*3,'accepted histories missing')
                    need(len(grade['cleanup'])==1 and grade['cleanup'][0]['removed'] is True and
                         grade['cleanup'][0]['absent'] is True and grade['cleanup'][0]['consumers']==[],
                         'accepted native output not safely retired')
                else:
                    refused=grade['candidate_refusal']
                    same([refused['stage'],refused['detail']['history']],['Reference','E05-helper-retains-Err0'],
                         'wrong-policy did not fail its independent ordinary Err0 oracle')
                    same([refused['detail']['actual'],refused['detail']['expected']],
                         [[dict(inputs=[2],ok=True,words=[0,0],fault=None)],
                          [dict(inputs=[2],ok=True,words=[1,0],fault=None)]],'wrong-policy value/cause changed')
                    need(grade['observations']==[] and grade['cleanup']==[] and c.r.owned==[],
                         'wrong policy continued into native work')
                report.update(verdict=grade['status'],grade_report=file_record(case_dir/'grade/report.json'))
        need(c.r.data['first_failure'] is None and c.r.data['failures']==[],'receiver infrastructure failed')
        for path, expected in c.r.actual_elfs.items():
            c.rt.same(c.focus.elf(path),expected,'final actual ELF changed')
        c.r.data['final_ELF_objects_rechecked']=True; c.r.save()
        # Poisoned host fixtures intentionally no longer satisfy c.r.guard.
        # Every nonpoisoned case has already run it inside publication/grading.
        guard(args); report.update(status='passed-body-control-case',commands=len(c.r.data['commands']),
                                  observations=len(c.r.data.get('observations',[])),retirements=len(c.r.data.get('cleanup',[])))
        save(); print(report['status']); return 0
    except BaseException as error:
        report.update(status='failed-body-control-case',first_failure=dict(type=type(error).__name__,message=str(error)))
        if c is not None: c.r.save()
        save(); raise


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision','controls-git'): p.add_argument('--'+name,required=True)
    for name in ('lake','build-report','runtime-root','output'): p.add_argument('--'+name,required=True,type=Path)
    p.add_argument('--_case',choices=IDS+HOST); args=p.parse_args()
    need(sys.flags.optimize in (0,1),'normal or one -O only')
    need(Path(__file__).resolve()==ROOT/PUBLIC/'body_controls.py','promote/freeze controller before use')
    args.output=args.output.absolute()
    for pin in (args.source_revision,args.controls_git):
        need(len(pin)==40 and all(c in '0123456789abcdef' for c in pin),'immutable Root-selected Git pin required')
    need(args.output.resolve()==args.output and args.output.is_relative_to(ROOT/'.local'),'canonical task output required')
    guard(args); raw,oracle=packet(args)
    if args._case: return run_case(args,raw,oracle)
    need(not args.output.exists(),'fresh output required'); args.output.mkdir(mode=0o700)
    write(args.output/'frozen-controls.json',raw)
    report=dict(schema='E05-body-controls/1',status='running',mode='optimized' if sys.flags.optimize else 'normal',
                source_revision=args.source_revision,controls_git=args.controls_git,controls_blob=blob(raw),
                model_requests=0,plan=[dict(id=i,kind='body' if i in IDS else 'host') for i in IDS+HOST],
                attempts=[],first_failure=None)
    def save():
        temp=args.output/'report.next.json'; temp.write_text(json.dumps(report,indent=2)+'\n'); temp.replace(args.output/'report.json')
    save()
    try:
        process=load('surface/tests/cross_layer/processes.py','_body_controls_process',args.source_revision)
        for row in report['plan']:
            guard(args)
            argv=[sys.executable,*(['-O'] if sys.flags.optimize else []),'-B',str(Path(__file__).resolve()),
                  '--source-revision',args.source_revision,'--controls-git',args.controls_git,
                  '--lake',str(args.lake),'--build-report',str(args.build_report),
                  '--runtime-root',str(args.runtime_root),'--output',str(args.output),'--_case',row['id']]
            attempt=dict(id=row['id'],argv=argv,cwd=str(ROOT),timeout=1800,outcome='attempted')
            report['attempts'].append(attempt); save()
            environment={k:os.environ[k] for k in ('PATH','HOME','LANG','LD_LIBRARY_PATH','TMPDIR') if k in os.environ}
            environment.update(PYTHONDONTWRITEBYTECODE='1',LC_ALL='C.UTF-8',TZ='UTC')
            attempt['environment']=environment; save()
            try: done=process.run_process(argv,cwd=ROOT,env=environment,timeout=1800,binary=True)
            except BaseException as error:
                attempt['outcome']=type(error).__name__
                for key in ('stdout','stderr'):
                    raw_stream=getattr(error,key,b'') or b''
                    write(args.output/(row['id']+'-'+key+'.bin'),raw_stream)
                save(); raise
            for key,raw_stream in (('stdout',done.stdout),('stderr',done.stderr)):
                target=args.output/(row['id']+'-'+key+'.bin'); write(target,raw_stream); attempt[key]=file_record(target)
            attempt.update(outcome='completed',returncode=done.returncode); save()
            need(done.returncode==0 and done.stdout==b'passed-body-control-case\n' and done.stderr==b'',
                 'fresh case failed: '+row['id'])
            result=json.loads((args.output/row['id']/'result.json').read_bytes())
            same([result['id'],result['mode'],result['status'],result['first_failure']],
                 [row['id'],report['mode'],'passed-body-control-case',None],'partial/wrong child result')
            attempt.update(validated=True,result=file_record(args.output/row['id']/'result.json')); save(); guard(args)
        need(len(report['attempts'])==22 and all(r.get('validated') is True for r in report['attempts']),
             'body/host cases incomplete')
        report.update(status='passed-bounded-E05-body-controls',body_cases=18,host_controls=4); save()
        print(report['status']); return 0
    except BaseException as error:
        report.update(status='failed-E05-body-controls',first_failure=dict(type=type(error).__name__,message=str(error)))
        save(); raise


if __name__=='__main__': raise SystemExit(main())
