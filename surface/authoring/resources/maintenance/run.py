"""Four fixed supplied-context E05 conditions; no automatic crash resume."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from types import ModuleType

sys.dont_write_bytecode=True
ROOT=next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
PUBLIC='surface/authoring/resources/maintenance/'
ORDER=['surface-full','core-full','core-focused','surface-focused']


def need(value,message):
    if not value: raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def git(*argv):
    result=subprocess.run(['git',*argv],cwd=ROOT,capture_output=True,timeout=60)
    need(result.returncode==0 and not result.stderr,'Git prerequisite failed')
    return result.stdout


def load(name,path,pin):
    source=ROOT/path;raw=source.read_bytes()
    need(raw==git('show',pin+':'+path),'source differs: '+path)
    module=ModuleType(name);module.__file__=str(source);sys.modules[name]=module
    exec(compile(raw,str(source),'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__)
    return module


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source-revision',required=True)
    for name in ('registration','packets','claude','lake','build-report','output'):
        p.add_argument('--'+name,required=True,type=Path)
    args=p.parse_args();out=args.output.absolute()
    need(sys.flags.optimize==0,'registered study controller uses normal Python')
    need(Path(__file__).resolve()==ROOT/PUBLIC/'run.py','use the frozen study controller')
    need(Path(__file__).read_bytes()==git('show',args.source_revision+':'+PUBLIC+'run.py'),'controller differs from producing Git')
    need(out.resolve()==out and out.is_relative_to(ROOT/'.local') and not out.exists(),'fresh owned output required')
    exchange=load('_e05_exchange',PUBLIC+'exchange.py',args.source_revision)
    metering=load('_e05_meter',PUBLIC+'meter.py',args.source_revision)
    process=load('_e05_process','surface/tests/cross_layer/processes.py',args.source_revision)
    registration=exchange.read_json(args.registration.read_bytes())
    # This registration is a fixed maintained Root selection, not offered request authority.
    need(args.registration.resolve()==ROOT/PUBLIC/'REGISTRATION.json','fixed registration path required')
    need(args.registration.read_bytes()==git('show',args.source_revision+':'+PUBLIC+'REGISTRATION.json'),
         'registration differs from producing Git')
    packets=args.packets.resolve();manifest_raw=(packets/'manifest.json').read_bytes()
    need(blob(manifest_raw)==registration['packet_manifest_blob'],'packet manifest differs')
    manifest=exchange.read_json(manifest_raw)
    need(manifest['schema']=='e05-supplied-context-packets/1','packet schema')
    need([x['id'] for x in manifest['conditions']]==ORDER,'condition order differs')
    need(registration['model']=='claude-opus-5-5' and registration['effort']=='max','model configuration differs')
    need(registration['max_requests_per_condition']==3 and registration['seconds_per_request']==900,
         'fixed request caps differ')
    cli=args.claude.resolve()
    need(cli.is_file() and os.access(cli,os.X_OK),'canonical executable Claude client required')
    def guard():
        need(git('rev-parse','HEAD').decode().strip()==args.source_revision,'producing HEAD changed')
        need(git('status','--porcelain','--untracked-files=normal')==b'','dirty producing checkout')
        need(hashlib.sha256(cli.read_bytes()).hexdigest()==registration['cli']['sha256'],'Claude executable changed')
        for record in registration['qualified_inputs']:
            path=ROOT/record['path']
            need(blob(path.read_bytes())==record['blob'],'qualified input changed: '+record['path'])
    def packet_file(record,key='file'):
        path=packets/record[key]
        need(path.resolve()==path and path.is_relative_to(packets),'redirected packet file')
        raw=path.read_bytes()
        need([len(raw),blob(raw),hashlib.sha256(raw).hexdigest()]==
             [record['bytes'],record['blob'],record['sha256']],'packet bytes differ')
        return raw
    guard()
    version=subprocess.run([str(cli),'--version'],capture_output=True,timeout=30)
    need(version.returncode==0 and version.stderr==b'' and version.stdout.decode().strip()==registration['cli']['version'],
         'Claude client version differs')
    import tiktoken
    need(tiktoken.__version__=='0.12.0','tokenizer version differs')
    encoders={k:tiktoken.get_encoding(k) for k in ('cl100k_base','o200k_base')}
    system=packet_file(manifest['system']).decode()
    base={k:packet_file(v) for k,v in manifest['baselines'].items()}
    prompts={r['id']:packet_file(r,'prompt') for r in manifest['conditions']}
    argv=[str(cli) if x=='ROOT_SELECTED_CANONICAL_CLAUDE' else system if x=='EXACT_SYSTEM_FIELD' else x
          for x in manifest['argv_template']]
    need(manifest['argv_template']==registration['argv_template'],'request argv template differs from registration')
    environment={k:os.environ[k] for k in ('PATH','HOME','USER','LANG','TMPDIR') if k in os.environ}
    environment.update(LC_ALL='C.UTF-8',TZ='UTC',PYTHONDONTWRITEBYTECODE='1')
    # Four rows exist and are saved before any provider can consume tokens.
    meter=metering.Meter(3);out.mkdir(mode=0o700)
    report=dict(schema='E05-supplied-context-study/1',status='running',source_revision=args.source_revision,
        started_utc=datetime.now(timezone.utc).isoformat(),registration=registration,
        model_requests=0,conditions=[dict(id=r['id'],attempts=[],accepted=False) for r in manifest['conditions']],
        first_failure=None,limits='One informed supplied-context task; no autonomous retrieval, static parity, held-out or minimum2x acceptance.')
    def save():
        report.update(meter=meter.snapshot(),summary=meter.summary())
        exchange.save(out/'study.json',report)
    save();active=None
    try:
        for row,item in zip(manifest['conditions'],report['conditions']):
            condition=row['language']+'/'+row['context']
            for number in range(1,4):
                guard();directory=out/row['id']/str(number);directory.parent.mkdir(exist_ok=True)
                prompt=prompts[row['id']]
                for index,old in enumerate(item['attempts'],1):
                    prompt+=(f'\nPrevious response {index}:\n'.encode()+old['response'].encode()+
                             f'\nChecker feedback {index}:\n'.encode()+old['feedback'].encode()+b'\n')
                request_id=row['id']+'-'+str(number)
                meter.begin(condition,request_id)
                active=dict(condition=condition,request_id=request_id,provider=None,outcome='orphan',visible=None)
                attempt=dict(number=number,request_id=request_id,status='intent',response='',feedback='',accepted=False)
                item['attempts'].append(attempt);report['model_requests']+=1;save()
                result=exchange.ask(argv,prompt,directory/'exchange',environment,timeout=900)
                active.update(provider=result['provider'],outcome=result['outcome'])
                attempt.update(exchange=str(directory/'exchange/request.json'),outcome=result['outcome'],
                               provider=result['provider'],status='provider-retained')
                save()  # Paid raw response precedes every compiler/grader check.
                provider=result['provider'] if type(result['provider']) is dict else {}
                response=provider.get('result','');response=response if type(response) is str else ''
                attempt['response']=response
                visible={name:sum(len(encoder.encode(text,disallowed_special=())) for text in
                         (system,prompt.decode('utf-8'),response)) for name,encoder in encoders.items()}
                active['visible']=visible
                checked=metering.audit(provider)
                operational=result['outcome']
                if operational=='submitted' and (provider.get('is_error') or
                        provider.get('stop_reason')!='end_turn' or type(provider.get('result')) is not str):
                    operational='provider-error'
                active['outcome']=operational
                if operational!='submitted' or not checked['comparable']:
                    meter.finish(condition,request_id,provider,outcome=operational,visible=visible)
                    attempt.update(status='stopped-provider',audit=checked);save()
                    raise ValueError('provider failure/unknown consumption retained; no automatic retry')
                try:
                    guard()
                    for name,raw in [('before.vive',base[row['language']]),('provider.vive',base['provider']),
                                     ('reply.utf8',response.encode())]:
                        exchange.durable(directory/name,raw)
                    submitted=directory/'submission'
                    submit_argv=[sys.executable,'-B',str(ROOT/PUBLIC/'submit.py'),
                        '--source-revision',args.source_revision,'--language',row['language'],
                        '--baseline',str(directory/'before.vive'),'--provider',str(directory/'provider.vive'),
                        '--reply',str(directory/'reply.utf8'),'--lake',str(args.lake),
                        '--build-report',str(args.build_report),'--output',str(submitted)]
                    attempt['grading_invocation']=dict(argv=submit_argv,cwd=str(ROOT),timeout=1800,outcome='attempted')
                    save()
                    host_before=exchange.host_snapshot();host_start=time.monotonic()
                    try:
                        grade=process.run_process(submit_argv,cwd=ROOT,timeout=1800,binary=True)
                    except BaseException as error:
                        attempt['grading_invocation']['outcome']=type(error).__name__
                        attempt['grading_invocation']['host']=exchange.host_delta(host_before,exchange.host_snapshot())
                        attempt['grading_invocation']['seconds']=time.monotonic()-host_start
                        for label in ('stdout','stderr'):
                            exchange.durable(directory/('grade-'+label+'.bin'),getattr(error,label,b'') or b'')
                        raise
                    attempt['grading_invocation'].update(outcome='completed',returncode=grade.returncode)
                    attempt['grading_invocation']['host']=exchange.host_delta(host_before,exchange.host_snapshot())
                    attempt['grading_invocation']['seconds']=time.monotonic()-host_start
                    exchange.durable(directory/'grade-stdout.bin',grade.stdout)
                    exchange.durable(directory/'grade-stderr.bin',grade.stderr)
                    answer=exchange.read_json((submitted/'submission.json').read_bytes())
                    need(grade.returncode in (0,2) and grade.stderr==b'' and answer['first_failure'] is None,
                         'grading infrastructure failed')
                    accepted=answer['status']=='accepted-body-submission'
                    need((grade.returncode==0)==accepted,'inconsistent submission verdict')
                    attempt.update(status='graded',accepted=accepted,grade=answer,
                        feedback=exchange.feedback(answer['stage'],answer['feedback'],ROOT).decode())
                    meter.finish(condition,request_id,provider,accepted=accepted,visible=visible)
                except BaseException:
                    # Complete provider usage survives a compiler/grader defect.
                    if meter.snapshot()['conditions'][condition][-1]['outcome']=='pending':
                        meter.finish(condition,request_id,provider,visible=visible)
                    save();raise
                item['accepted']=accepted;save()
                if accepted: break
        guard()
        report['status']='complete-bounded-E05-study' if meter.summary()['comparison_ready'] else 'complete-with-unaccepted-E05-conditions'
        save()
    except BaseException as error:
        # Supplemental tokenization, journal or grader faults cannot make an
        # already returned, completely metered provider response a free attempt.
        if active is not None:
            collected=getattr(error,'e05_exchange',None)
            if type(collected) is dict:
                active.update(provider=collected['provider'],outcome=collected['outcome'])
                attempt.update(status='failed-exchange-persistence',exchange_failure=collected)
            pending=meter.snapshot()['conditions'][active['condition']][-1]
            if pending['outcome']=='pending':
                meter.finish(active['condition'],active['request_id'],active['provider'],
                             outcome=active['outcome'],visible=active['visible'])
        report.update(status='stopped-E05-study',first_failure=dict(type=type(error).__name__,message=str(error)))
        save();raise
    print(report['status']);return 0 if report['status']=='complete-bounded-E05-study' else 2


if __name__=='__main__': raise SystemExit(main())
