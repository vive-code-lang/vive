"""One fresh E05 body submission through the ordinary publication and grader."""
import argparse
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
PUBLIC = 'surface/authoring/resources/maintenance/'
BEFORE = {'surface':'adb5afc0000102f213ec1c3a75bde0649f2e8ca4',
          'core':'3584770d0755749ec1e9fc6cb5b2ab3c286901a3'}
PROVIDER = 'aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614'


def need(value, message):
    if not value: raise ValueError(message)


def blob(raw):
    import hashlib
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def write(path, raw, mode=0o640):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as stream: stream.write(raw)
    path.chmod(mode)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision','language','lake'): parser.add_argument('--'+name,required=True)
    for name in ('baseline','provider','reply','build-report','output'):
        parser.add_argument('--'+name,required=True,type=Path)
    args = parser.parse_args(); c=None
    need(args.language in BEFORE,'host language')
    out=args.output.absolute()
    need(out.resolve()==out and out.is_relative_to(ROOT/'.local') and not out.exists(),'fresh owned output')
    out.mkdir(mode=0o700)
    report=dict(schema='E05-body-submission/1',status='running',source_revision=args.source_revision,
                language=args.language,accepted=False,stage=None,feedback=None,first_failure=None)
    def save():
        temporary=out/'submission.next.json'
        with temporary.open('w') as stream:
            json.dump(report,stream,indent=2,allow_nan=False);stream.write('\n')
        temporary.replace(out/'submission.json')
    save()
    try:
        def git(*argv):
            done=subprocess.run(['git',*argv],cwd=ROOT,capture_output=True,timeout=60)
            need(done.returncode==0 and not done.stderr,'Git prerequisite')
            return done.stdout
        need(git('rev-parse','HEAD').decode().strip()==args.source_revision,'HEAD changed')
        need(git('status','--porcelain','--untracked-files=normal')==b'','dirty checkout')
        need(Path(__file__).resolve()==ROOT/PUBLIC/'submit.py','use the frozen submission helper')
        need(Path(__file__).read_bytes()==git('show',args.source_revision+':'+PUBLIC+'submit.py'),
             'submission helper differs from producing Git')
        baseline=args.baseline.read_bytes(); provider=args.provider.read_bytes(); reply=args.reply.read_bytes()
        need(blob(baseline)==BEFORE[args.language],'frozen before source differs')
        need(blob(provider)==PROVIDER,'frozen provider differs')
        candidate=out/'work/client.vive'; declaring=candidate.parent/'provider.vive'
        write(candidate,baseline,0o644);write(declaring,provider,0o644)
        source=ROOT/PUBLIC/'prepare.py'; raw=source.read_bytes()
        need(raw==git('show',args.source_revision+':'+PUBLIC+'prepare.py'),'prepare source differs')
        prep=importlib.util.module_from_spec(importlib.util.spec_from_file_location('_e05_submission_prepare',source))
        sys.modules[prep.__name__]=prep
        exec(compile(raw,str(source),'exec',dont_inherit=True,optimize=sys.flags.optimize),prep.__dict__)
        c=prep.prepare(SimpleNamespace(source_revision=args.source_revision,lake=args.lake,
            build_report=args.build_report,candidate=candidate,language=args.language,
            candidate_snapshot=out/'before-snapshot.json',profile='e05',artifacts=out/'grade'))
        body=prep.load(ROOT/PUBLIC/'body.py','_e05_submission_body',args.source_revision)
        c.body_edit=prep.load(ROOT/'surface/tools/edit.py','_e05_submission_edit',args.source_revision)
        c.body_inspector=ROOT/PUBLIC/'BodyBoundary.lean'
        c.r.bind(args.source_revision,PUBLIC+'submit.py')
        before=c.grader.snapshot_candidate(candidate)
        write(out/'before-snapshot.json',(json.dumps(before)+'\n').encode())
        try:
            published=body.publish_prepared(c,args.language,candidate,reply,before)
        except body.Refused as error:
            report.update(status='rejected-body-submission',stage=error.stage,feedback=error.detail)
        else:
            grade=c.grader.grade_prepared(c,args.language,candidate,published)
            accepted=grade['status']=='accepted-finite-E05-candidate'
            report.update(status='accepted-body-submission' if accepted else 'rejected-body-submission',
                accepted=accepted,stage='accepted' if accepted else grade['candidate_refusal']['stage'],
                feedback={'status':grade['status']} if accepted else grade['candidate_refusal']['detail'],
                complete_candidate=c.grader.snapshot_candidate(candidate))
        for path,expected in c.r.actual_elfs.items():
            c.rt.same(c.focus.elf(path),expected,'final actual Core ELF changed')
        c.r.data['final_ELF_objects_rechecked']=True;c.r.save();save()
        print(report['status']);return 0 if report['accepted'] else 2
    except BaseException as error:
        report.update(status='failed-body-submission',stage='infrastructure',accepted=False,
                      first_failure=dict(type=type(error).__name__,message=str(error)))
        if c is not None: c.r.save()
        save();raise


if __name__=='__main__': raise SystemExit(main())
