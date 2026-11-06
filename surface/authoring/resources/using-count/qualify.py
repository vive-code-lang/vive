"""Focused Source/Core policy qualification; no model requests or speed claim."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE='surface/authoring/resources/using-count/'
MAINT='surface/authoring/resources/maintenance/'
OLD='surface/tests/context/focused-edits/'
CASES='aa82f4cb3ba0642851f97654f0acea4f1dbc0768'
CORE='c3536d893cb593494159e5b76d5b5329f6f5a9f2'
def need(v,m):
    if not v:raise ValueError(m)
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT,timeout=60)
def snapshot(path):
    s=path.lstat();raw=path.read_bytes();t=path.lstat();fields=lambda v:[v.st_dev,v.st_ino,v.st_size,v.st_mtime_ns,v.st_ctime_ns,v.st_mode,v.st_uid,v.st_nlink]
    need(fields(s)==fields(t),'input changed during snapshot');return dict(path=str(path),blob=blob(raw),bytes=len(raw),identity=fields(s))
def write(path,raw,mode=0o644):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as stream:stream.write(raw)
    path.chmod(mode)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--source-revision',required=True)
    p.add_argument('--lake',required=True);p.add_argument('--build-report',required=True,type=Path)
    p.add_argument('--runtime-root',required=True,type=Path);p.add_argument('--output',required=True,type=Path);args=p.parse_args()
    need(sys.flags.optimize==0,'normal controller only');need(Path(__file__).resolve()==ROOT/HERE/'qualify.py','freeze public source first')
    out=args.output.absolute();need(out.resolve()==out and out.is_relative_to(ROOT/'.local') and not out.exists(),'fresh owned output required');out.mkdir(mode=0o700)
    report=dict(schema='using-count-source-Core-qualification/1',status='running',source_revision=args.source_revision,plan=[],attempts=[],first_failure=None,model_requests=0,limits='Seven informed independent histories, Source and handwritten Core, Reference/O2 plus two wrong-policy controls and focused E05 regressions. No static parity, source2x, compiler/native theorem or deployment claim.')
    def save():
        temp=out/'report.next.json';temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(out/'report.json')
    def guard():
        need(git('rev-parse','HEAD').decode().strip()==args.source_revision and git('status','--porcelain','--untracked-files=normal')==b'','source/HEAD changed')
        for row in report['plan']:need(snapshot(Path(row['candidate']))==row['snapshot'],'candidate changed')
    try:
        guard();provider=git('show','7a9aa1b858579e54110695b1252e3bf868365551:surface/tests/resources/count-iteration/preserved/provider.vive');need(blob(provider)=='aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614','provider differs')
        inventory=json.loads(git('show',CORE+':'+OLD+'core-controls/materialized.json'));source_plan=json.loads(git('show','883c45a7edcd1c9130f96296528a78725d10c8a4:'+OLD+'runtime-plan.json'))
        def historical(language,case,edition):
            raw=(args.runtime_root/('Source' if language=='surface' else 'Core')/case/(edition+'.vive')).read_bytes();items=source_plan['Source_units'] if language=='surface' else inventory['units'];matches=[r for r in items if r['case']==case and r['edition' if language=='surface' else 'kind']==edition]
            need(len(matches)==1 and [blob(raw),len(raw)]==[matches[0]['blob'],matches[0]['bytes']],'historical authored input differs');return raw
        sources={policy:git('show',CASES+':'+HERE+policy+'.vive') for policy in ('keep','replace')}
        controls={policy:historical('core','E03-keep-read-error-zero','after' if policy=='keep' else 'before') for policy in sources}
        groups=[]
        for policy in ('replace','keep'):
            groups.extend([(policy+'-Source','surface','using-'+policy,sources[policy],'positive'),(policy+'-Core','core','using-'+policy,controls[policy],'positive')])
        for policy,other in [('replace','keep'),('keep','replace')]:groups.append((policy+'-wrong-policy','surface','using-'+policy,sources[other],'wrong-policy'))
        groups.extend([('E05-Source-regression','surface','e05',historical('surface','E05-retained-helper-error-zero','after'),'E05-positive'),('E05-Core-owner-regression','core','e05',historical('core','E05-retained-helper-error-zero','bad'),'E05-owner-refusal')])
        for label,language,profile,raw,kind in groups:
            path=out/'inputs'/label/'client.vive';write(path,raw,0o640);write(path.parent/'provider.vive',provider);snap=snapshot(path);snapshot_path=path.parent/'snapshot.json';write(snapshot_path,(json.dumps(snap,indent=2)+'\n').encode());report['plan'].append(dict(label=label,language=language,profile=profile,kind=kind,candidate=str(path),snapshot=snap,snapshot_path=str(snapshot_path),artifacts=str(out/'grades'/label)))
        need(len(report['plan'])==8,'incomplete fixed groups');(out/'grades').mkdir();save();guard()
        for row in report['plan']:
            guard();argv=[sys.executable,'-B',str(ROOT/MAINT/'prepare.py'),'--source-revision',args.source_revision,'--candidate',row['candidate'],'--candidate-snapshot',row['snapshot_path'],'--language',row['language'],*(['--profile',row['profile']] if row['profile']!='e05' else []),'--lake',args.lake,'--build-report',str(args.build_report),'--artifacts',row['artifacts']];attempt=dict(label=row['label'],argv=argv,cwd=str(ROOT),outcome='attempted');report['attempts'].append(attempt);save();directory=out/'streams'/row['label'];directory.mkdir(parents=True)
            with (directory/'stdout.bin').open('xb') as stdout,(directory/'stderr.bin').open('xb') as stderr:
                with subprocess.Popen(argv,cwd=ROOT,stdout=stdout,stderr=stderr,start_new_session=True) as process:attempt['pid']=process.pid;save();code=process.wait()
            attempt.update(outcome='completed',returncode=code);save();result=json.loads((Path(row['artifacts'])/'report.json').read_bytes());kind=row['kind'];stem='E05' if row['profile']=='e05' else 'using-count-'+row['profile'].removeprefix('using-');expected=('accepted-finite-'+stem+'-candidate') if kind in ('positive','E05-positive') else ('rejected-'+stem+'-candidate')
            need(result['status']==expected and result['first_failure'] is None and result['failures']==[],'unexpected verdict or grader failure: '+row['label']);need(result['final_ELF_objects_rechecked'] is True and (directory/'stderr.bin').read_bytes()==b'','failed outer tool/final check')
            obs=result['observations'];cleanup=result['cleanup']
            if kind in ('positive','E05-positive'):
                n=3 if kind=='E05-positive' else 7;need(code==0 and len(obs)==2*n and [x['backend'] for x in obs]==['Reference']*n+['native']*n,'missing profile observations');need(len(cleanup)==1 and cleanup[0]['removed'] is True and cleanup[0]['absent'] is True and cleanup[0]['consumers']==[],'native cleanup incomplete')
            elif kind=='wrong-policy':
                need(code==2 and len(obs)==2 and all(x['backend']=='Reference' for x in obs) and cleanup==[],'wrong policy executed native or wrong prefix')
                refused=result['candidate_refusal'];want=9 if row['profile']=='using-replace' else 0;actual=0 if want==9 else 9
                need(refused==dict(stage='Reference',detail=dict(history='primary-zero-close-nine',actual=[dict(inputs=[2],ok=True,words=[1,actual],fault=None)],expected=[dict(inputs=[2],ok=True,words=[1,want],fault=None)])),'wrong-policy causal mismatch')
            else:
                need(code==2 and obs==[] and cleanup==[],'default owner refusal executed client');refused=result['candidate_refusal'];need(refused['stage']=='client-check' and "'h' is not definitely live (possibly moved, dropped, or uninitialized)" in refused['detail']['stderr'],'default owner refusal cause')
            expected_actors=(39 if row['language']=='surface' else 35) if kind=='positive' else 17 if kind=='wrong-policy' else 23 if kind=='E05-positive' else 3
            need(len(result['commands'])==expected_actors,'changed bounded actor count');attempt.update(validated=True,verdict=result['status'],actors=expected_actors,Reference=sum(x['backend']=='Reference' for x in obs),native=sum(x['backend']=='native' for x in obs),retirements=len(cleanup));save()
        guard();need(sum(r['actors'] for r in report['attempts'])==208,'incomplete208 targets');report['status']='passed-bounded-using-count-Source-Core-qualification';save();print(report['status']);return 0
    except BaseException as error:report.update(status='failed-using-count-qualification',first_failure=dict(type=type(error).__name__,message=str(error)));save();raise


if __name__=='__main__':raise SystemExit(main())
