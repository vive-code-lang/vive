"""Real loader/decoder histories, separate from supplied-envelope controls."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[4]
sys.path.insert(0,str(ROOT))
from surface.tools.checked_snapshot import SnapshotUnavailable,decode_snapshot
from surface.tools.sealed_query import ProviderRejected,SealedQuery

PACKET=Path(__file__).parent/'native'


def require(condition,message):
    if not condition:raise RuntimeError(message)


def git(*arguments):
    return subprocess.check_output(['git',*arguments],cwd=ROOT)


class RecordedQuery(SealedQuery):
    def _execute(self,*arguments):
        stdout,stderr,status=super()._execute(*arguments)
        prefix=self.output/('query-'+str(self._calls))
        prefix.mkdir()
        (prefix/'stdout.json').write_bytes(stdout)
        (prefix/'stderr.txt').write_bytes(stderr)
        (prefix/'process.json').write_text(json.dumps(dict(returncode=status,
            argv=['declarations','--snapshot',arguments[0]],cwd=str(arguments[1]),
            environment=dict(LC_ALL='C',TZ='UTC'),artifact_blob=self.artifact_blob,
            build_record_blob=self.record_blob),indent=2)+'\n')
        return stdout,stderr,status


def changed(operation):
    try:operation()
    except SnapshotUnavailable as error:
        require(error.reason=='provider-changed','wrong refusal: '+error.reason)
    else:raise RuntimeError('changed provider observation was accepted')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifact',type=Path,required=True)
    parser.add_argument('--build-record',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args();output=args.output.resolve()
    require(not output.exists(),'use a new output directory')
    revision=git('rev-parse','HEAD').decode().strip()
    guarded=['surface/tools/checked_snapshot.py','surface/tools/sealed_query.py',
             'surface/tests/context/checked-snapshot/','surface/tests/context/captured-query/approval.json']
    require(not git('status','--porcelain','--',*guarded),'guarded code/fixtures must be committed')
    approval=json.loads((ROOT/'surface/tests/context/captured-query/approval.json').read_text())
    record=args.build_record.read_bytes()
    report=dict(schema='actual-loader-observation-qualification/1',status='running',
        source_revision=revision,driver_python_mode='optimized' if sys.flags.optimize else 'normal',
        approved_historical_build=approval['build_revision'],artifact=approval['artifact'],
        cases=[],query_processes=0,Core_builds=0,provider_operations=0,
        generated_client_execution=False,public_basis=False)
    output.mkdir(parents=True)
    def save():(output/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    save()
    def capture(destination):
        query=RecordedQuery.capture(args.artifact,expected_blob=approval['artifact']['blob'],
            expected_bytes=approval['artifact']['bytes'],build_record=record,
            expected_record_blob=approval['build_record_blob'])
        query.output=destination
        return query
    try:
        for case in ('H01','H02','H03','H04','H05'):
            destination=output/case;destination.mkdir()
            root=destination/'root.vive';root.write_bytes((PACKET/'root.vive').read_bytes())
            a=destination/'a.vive';b=destination/'b.vive'
            helper=(PACKET/'helper.vive').read_bytes();a.write_bytes(helper);b.write_bytes(helper)
            selected=destination/'selected.vive';selected.symlink_to(a.name)
            requested=root
            if case=='H04':
                other=destination/'root-copy.vive';other.write_bytes(root.read_bytes())
                requested=destination/'asked.vive';requested.symlink_to(root.name)
            if case=='H05':
                root.write_bytes((PACKET/'invalid-body.vive').read_bytes())
                with capture(destination) as query:
                    try:query.snapshot(root,cwd=ROOT/'core')
                    except ProviderRejected as error:
                        require(b"unknown slot 'missing'" in error.stderr,'expected body-slot rejection')
                    else:raise RuntimeError('invalid body was accepted')
                report['cases'].append(dict(case=case,status='passed-real-body-slot-rejection'))
                report['query_processes']+=1;save();continue
            with capture(destination) as query:
                first=decode_snapshot(requested,query.snapshot(requested,cwd=ROOT/'core'))
                require([row[0] for row in first.sources]==[str(root),str(a)],'unexpected initial source order')
                first_sources=first.sources
                if case=='H02':selected.unlink();selected.symlink_to(b.name);first.check_bytes()
                if case=='H03':
                    a.write_bytes((PACKET/'helper-edited.vive').read_bytes());changed(first.check_bytes)
                if case=='H04':requested.unlink();requested.symlink_to(other.name);changed(first.check_bytes)
                final=decode_snapshot(requested,query.snapshot(requested,cwd=ROOT/'core'))
                require(first._interface_bytes==final._interface_bytes,'public interface unexpectedly changed')
                require(first.sources==first_sources,'baseline observation was rewritten')
                if case=='H01':first.require_same(final)
                else:changed(lambda:first.require_same(final))
                if case=='H02':
                    require([row[0] for row in final.sources]==[str(root),str(b)],'loader missed canonical retarget')
                if case=='H03':
                    require(final.sources[1][1]==(PACKET/'helper-edited.vive').read_text(), 'wrong final helper body')
                if case=='H04':require(final.entry==str(other),'loader missed requested root retarget')
            report['cases'].append(dict(case=case,status='passed-real-loader-and-decoder',
                unchanged_interface=True,original_byte_check=('passes' if case in ('H01','H02') else 'refuses'),
                initial_sources=[row[0] for row in first.sources],final_sources=[row[0] for row in final.sources]))
            report['query_processes']+=2;save()
        require(git('rev-parse','HEAD').decode().strip()==revision,'HEAD changed during qualification')
        require(not git('status','--porcelain','--',*guarded),'guarded source changed during qualification')
        report['status']='passed-five-real-histories'
        report['limits']=['No combined captured compiler/Source facts bridge, final publication races or public basis.',
            'Artifact/build correspondence, executor/launcher/Python/kernel/dynamic runtime remain trusted.',
            'Finite checked metadata histories, not provider operations, generated client execution or native proof.']
    except BaseException as error:
        report['status']='failed';report['failure']=str(error);raise
    finally:save()
    print(json.dumps(dict(status=report['status'],source_revision=revision,
                          query_processes=report['query_processes'],output=str(output))))


if __name__=='__main__':main()
