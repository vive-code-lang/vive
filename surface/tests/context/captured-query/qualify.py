"""Actual approved Core query gate; no build, stand-in or application execution."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tools.sealed_query import ProviderRejected, SealedQuery

SOURCE = '80f26bfb8033e367f12ff4247b03d3bd09d3458b'
PROVIDERS = [('ordinary', 'surface/tests/resources/count-iteration/preserved/provider.vive'),
             ('retained', 'surface/tests/resources/count-iteration/scopes/providers/retained.vive')]
INVALID = 'proc broken in x:word ok x\n  set missing 0\n  return ok\nend\n'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def canonical(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def expected_interface(retained=False):
    # Literal Q01 masks/names; never derive expected fields from native output.
    owner=dict(kind='nominal',name='Reader',arguments=[])
    word=dict(kind='word')
    def procedure(name,mask):
        return dict(name=name,params=[],keyParams=[],orderParams=[],formals=[
            dict(name='resource',ty=owner,entry=mask[0],ok=mask[1],err=mask[2],loanFrom=None),
            dict(name='data',ty=word,entry=False,ok=True,err=True,loanFrom=None)])
    rows=[procedure('open_reader',(False,True,False)),
          procedure('read_reader',(True,True,True)),
          procedure('close_reader',(True,False,False))]
    if retained:
        rows.append(procedure('refuse_close_reader',(True,False,True)))
    return dict(procedures=rows,nominals=[dict(name='Reader',params=[],resource=True,
        hostOwned=False,constructible=False,anchor=None,fields=[])])


class ObservedQuery(SealedQuery):
    def _execute(self,*args):
        stdout,stderr,status=super()._execute(*args)
        directory=self.output/('query-'+str(self._calls))
        directory.mkdir()
        (directory/'stdout.json').write_bytes(stdout)
        (directory/'stderr.txt').write_bytes(stderr)
        evidence=dict(returncode=status,provider=args[0],cwd=str(args[1]),
            argv=['declarations','--snapshot',args[0]],environment=dict(LC_ALL='C',TZ='UTC'),
            artifact_blob=self.artifact_blob,build_record_blob=self.record_blob,
            fd_seals=fcntl.fcntl(self._fd,fcntl.F_GET_SEALS),
            stdout_bytes=len(stdout),stderr_bytes=len(stderr))
        (directory/'process.json').write_text(json.dumps(evidence,indent=2)+'\n')
        return stdout,stderr,status


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifact',type=Path,required=True)
    parser.add_argument('--build-record',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    output=args.output.resolve()
    require(not output.exists(),'output must be a new task directory')
    revision=git('rev-parse','HEAD').decode().strip()
    guarded=['surface/tools/sealed_query.py','surface/tests/context/captured-query/']
    require(not git('status','--porcelain','--',*guarded),'query code/fixtures must be committed')
    approval=json.loads((Path(__file__).parent/'approval.json').read_text())
    raw_record=args.build_record.read_bytes()
    require(blob(raw_record)==approval['build_record_blob'],'wrong build record bytes')
    record=json.loads(raw_record)
    require(record['build_revision']==approval['build_revision'],'wrong historical build')
    require(record['Core_tree_at_build']==approval['Core_tree_at_build'],'wrong historical Core tree')
    require(len(record['source_inventory'])==approval['historical_source_files'],'wrong historical inventory count')
    require(sum(row['bytes'] for row in record['source_inventory'])==approval['historical_source_bytes'],
            'wrong historical inventory bytes')
    require(len({row['path'] for row in record['source_inventory']})==len(record['source_inventory']),
            'duplicate historical inventory path')
    output.mkdir(parents=True)
    inputs=output/'inputs';inputs.mkdir()
    (inputs/'build-record.json').write_bytes(raw_record)
    (inputs/'approval.json').write_bytes((Path(__file__).parent/'approval.json').read_bytes())
    report=dict(schema='real-sealed-query-qualification/1',status='running',source_revision=revision,
                driver_python_mode='optimized' if sys.flags.optimize else 'normal',
                approved_historical_build=approval['build_revision'],artifact=approval['artifact'],
                cases=[],query_processes=0,Core_builds=0,provider_operations=0,
                client_Core_Reference_native=0,public_basis=False)
    def save(): (output/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def capture():
        return ObservedQuery.capture(args.artifact,expected_blob=approval['artifact']['blob'],
            expected_bytes=approval['artifact']['bytes'],build_record=raw_record,
            expected_record_blob=approval['build_record_blob'])
    save()
    try:
        for label,path in PROVIDERS:
            raw=git('show',SOURCE+':'+path)
            provider=inputs/(label+'.vive');provider.write_bytes(raw)
            expected=dict(version=1,entry=str(provider),sources=[[str(provider),raw.decode('utf-8')]],
                          interface=expected_interface(retained=label=='retained'))
            destination=output/label;destination.mkdir()
            with capture() as query:
                query.output=destination
                if label=='ordinary':
                    # Retain the actual sealed bytes for exact future replay.
                    with (inputs/'declarations.elf').open('wb') as stream:
                        offset=0
                        while chunk:=os.pread(query._fd,1048576,offset):
                            stream.write(chunk);offset+=len(chunk)
                    require(offset==approval['artifact']['bytes'],'wrong retained artifact size')
                first=query.snapshot(provider,cwd=ROOT/'core')
                second=query.snapshot(provider,cwd=ROOT/'core')
                require(canonical(first)==canonical(expected),label+' initial literal mismatch')
                require(canonical(second)==canonical(expected),label+' final literal mismatch')
            report['query_processes']+=2
            report['cases'].append(dict(case=label,status='passed-two-real-snapshots',
                provider_fixture_git=SOURCE,provider_fixture_path=path,
                selected_source_bytes=len(raw),expected_public_procedures=len(expected['interface']['procedures'])))
            save()
        provider=inputs/'invalid.vive';provider.write_text(INVALID)
        destination=output/'invalid';destination.mkdir()
        with capture() as query:
            query.output=destination
            try:
                query.snapshot(provider,cwd=ROOT/'core')
            except ProviderRejected:
                pass
            else:
                raise RuntimeError('actual invalid provider did not exit65')
        report['query_processes']+=1
        report['cases'].append(dict(case='invalid',status='passed-actual-Core-exit65'))
        require(git('rev-parse','HEAD').decode().strip()==revision,'HEAD changed during qualification')
        require(not git('status','--porcelain','--',*guarded),'guarded source changed during qualification')
        report['status']='passed-real-query-only'
        report['limits']=['No general snapshot decoder/final freshness/Source bridge/public facts basis.',
            'Native query/build correspondence, launcher/Python/kernel/dynamic runtime remain trusted.',
            'No client admission, Reference/native application, performance or whole-agent gain.']
    except BaseException as error:
        report['status']='failed';report['failure']=str(error)
        raise
    finally:
        save()
    print(json.dumps(dict(status=report['status'],source_revision=revision,
                          query_processes=report['query_processes'],output=str(output))))


if __name__=='__main__':
    main()
