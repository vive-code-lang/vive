"""Eight frozen development calibrations; no model requests, unrun draft."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
PUBLIC='surface/authoring/resources/maintenance/'
FIXTURES='surface/tests/context/focused-edits/'
CASE='E05-retained-helper-error-zero'

def need(v,m):
    if not v:raise ValueError(m)
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT,timeout=60)
def data(pin,path):return json.loads(git('show',pin+':'+path))
def snapshot(path):
    s=path.lstat();raw=path.read_bytes();t=path.lstat()
    fields=lambda x:[x.st_dev,x.st_ino,x.st_size,x.st_mtime_ns,x.st_ctime_ns,x.st_mode,x.st_uid,x.st_nlink]
    need(fields(s)==fields(t),'candidate changed during snapshot')
    return dict(path=str(path),bytes=len(raw),blob=blob(raw),identity=fields(s))
def write(path,raw,mode=0o644):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as stream:stream.write(raw)
    path.chmod(mode)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--source-revision',required=True)
    p.add_argument('--lake',required=True);p.add_argument('--build-report',required=True,type=Path)
    p.add_argument('--runtime-root',required=True,type=Path);p.add_argument('--output',required=True,type=Path)
    p.add_argument('--core-suffix',action='store_true',help='Run only Core alternative/consume conditions after a separately reviewed historical prefix; never claim a fresh eight-case run')
    args=p.parse_args();out=args.output.absolute();need(sys.flags.optimize==0,'normal controller only; no optimized claim')
    need(Path(__file__).resolve()==ROOT/PUBLIC/'calibrate.py','promote/freeze source before calibration')
    need(out.resolve()==out and out.is_relative_to(ROOT/'.local') and not out.exists(),'fresh owned output required');out.mkdir(mode=0o700)
    report=dict(schema='E05-arbitrary-candidate-calibration/1',status='running',source_revision=args.source_revision,attempts=[],plan=[],first_failure=None,model_requests=0,limits='Eight informed candidate calibrations, three literal histories, Reference/O2 only; no matched static parity or whole-agent acceptance.')
    def save():
        temp=out/'report.next.json';temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(out/'report.json')
    def guard():
        need(git('rev-parse','HEAD').decode().strip()==args.source_revision,'HEAD changed')
        need(git('status','--porcelain','--untracked-files=normal')==b'','dirty source')
        for row in report['plan']:need(snapshot(Path(row['candidate']))==row['snapshot'],'calibration input changed')
    try:
        guard();plan=data('883c45a7edcd1c9130f96296528a78725d10c8a4',FIXTURES+'runtime-plan.json')
        inventory=data('c3536d893cb593494159e5b76d5b5329f6f5a9f2',FIXTURES+'core-controls/materialized.json')
        provider=git('show','7a9aa1b858579e54110695b1252e3bf868365551:surface/tests/resources/count-iteration/preserved/provider.vive')
        need(blob(provider)=='aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614','wrong typed provider')
        raw={}
        for language in ('surface','core'):
            for edition in ('before','after',*(['bad'] if language=='core' else [])):
                path=args.runtime_root/('Source' if language=='surface' else 'Core')/CASE/(edition+'.vive');text=path.read_bytes()
                entries=plan['Source_units'] if language=='surface' else inventory['units']
                matches=[r for r in entries if r['case']==CASE and r['edition' if language=='surface' else 'kind']==edition]
                need(len(matches)==1 and [len(text),blob(text)]==[matches[0]['bytes'],matches[0]['blob']],'frozen authored input differs');raw[language,edition]=text
        source=raw['surface','after'];old=b'  return Err(0);\n';need(source.count(old)==1,'unique helper body')
        raw['surface','alternative']=source.replace(old,b'  code := Code(0); return Err(code);\n',1)
        raw['surface','bad']=source.replace(old,b'  closed := close_reader(h); return Err(0);\n',1)
        core=raw['core','after'];old=b'  set tag 1\n  set payload 0\n';need(core.count(old)==1,'unique Core relay body')
        raw['core','alternative']=core.replace(old,b'  set payload 0\n  set tag 1\n',1).replace(b'\n',b'\r\n')
        for language in ('surface','core'):
            for variant,edition in [('positive','after'),('wrong-result','before'),('alternative','alternative'),('consume-owner','bad')]:
                directory=out/'inputs'/(language+'-'+variant);candidate=directory/'client.vive';write(candidate,raw[language,edition],0o640);write(directory/'provider.vive',provider)
                snap=snapshot(candidate);snapshot_path=directory/'snapshot.json';write(snapshot_path,(json.dumps(snap,indent=2)+'\n').encode())
                report['plan'].append(dict(label=language+'-'+variant,language=language,variant=variant,candidate=str(candidate),snapshot=snap,snapshot_path=str(snapshot_path),artifacts=str(out/'grades'/(language+'-'+variant)),expected='accepted-finite-E05-candidate' if variant in ('positive','alternative') else 'rejected-E05-candidate'))
        need(len(report['plan'])==8,'calibration input inventory incomplete')
        if args.core_suffix:
            report['unrun_inputs']=report['plan'][:6];report['plan']=report['plan'][6:]
            report['mode']='two-case-Core-suffix; historical prefix not rerun or independently qualified here'
        else:report['mode']='complete-eight-case-calibration'
        (out/'grades').mkdir();save();guard()
        for row in report['plan']:
            guard();label=row['label'];argv=[sys.executable,'-B',str(ROOT/PUBLIC/'prepare.py'),'--source-revision',args.source_revision,'--language',row['language'],'--candidate',row['candidate'],'--candidate-snapshot',row['snapshot_path'],'--lake',args.lake,'--build-report',str(args.build_report),'--artifacts',row['artifacts']]
            record=dict(label=label,argv=argv,cwd=str(ROOT),outcome='attempted');report['attempts'].append(record);save()
            streams=out/'streams'/label;streams.mkdir(parents=True)
            with (streams/'stdout.bin').open('xb') as stdout,(streams/'stderr.bin').open('xb') as stderr:
                with subprocess.Popen(argv,cwd=ROOT,stdout=stdout,stderr=stderr,start_new_session=True) as process:
                    record['pid']=process.pid;save();code=process.wait()
            record.update(outcome='completed',returncode=code);save()
            result=json.loads((Path(row['artifacts'])/'report.json').read_bytes());need(result['status']==row['expected'],'unexpected candidate verdict: '+label)
            need(result['first_failure'] is None and result['failures']==[] and result['final_ELF_objects_rechecked'] is True,'grader/infrastructure failure')
            need((streams/'stderr.bin').read_bytes()==b'','grader stderr not ordinary candidate refusal')
            observations=result['observations'];cleanup=result['cleanup'];variant=row['variant']
            if variant in ('positive','alternative'):
                need(code==0 and len(observations)==6 and len(cleanup)==1,'positive coverage/cleanup')
                need([x['backend'] for x in observations]==['Reference']*3+['native']*3,'positive backend order')
                need(cleanup[0]['removed'] is True and cleanup[0]['absent'] is True and cleanup[0]['consumers']==[],'native retirement incomplete')
            else:
                need(code==2 and cleanup==[] and observations==[],'refusal executed native or released observation')
                refused=result['candidate_refusal'];stage=refused['stage'];detail=refused['detail']
                if variant=='wrong-result':
                    need(stage=='Reference' and detail['history']=='E05-helper-retains-Err0','wrong-result causal stage')
                    need(detail['actual']==[dict(inputs=[2],ok=True,words=[0,0],fault=None)] and detail['expected']==[dict(inputs=[2],ok=True,words=[1,0],fault=None)],'wrong ordinary error-zero cause')
                elif row['language']=='surface':need(stage=='Source-check' and detail['diagnostic']['code']=='S_RESOURCE','wrong Surface owner cause')
                else:need(stage=='client-check' and 'relay' in detail['stderr'] and "'h' is not definitely live (possibly moved, dropped, or uninitialized)" in detail['stderr'],'wrong Core owner cause')
            record.update(validated=True,verdict=result['status'],actors=len(result['commands']),observations=len(observations),native_retirements=len(cleanup));save()
        guard();report['status']='passed-bounded-E05-Core-suffix' if args.core_suffix else 'passed-bounded-E05-grader-calibration';save();print(report['status']);return 0
    except BaseException as error:
        report.update(status='failed-E05-grader-calibration',first_failure=dict(type=type(error).__name__,message=str(error)));save();raise


if __name__=='__main__':raise SystemExit(main())
