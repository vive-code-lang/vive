"""Run eighteen isolated saved-receipt corruption controls.

Only the exact committed audit.py + special_audit.py execute, in fresh isolated
readers. Each owned regular-file copy must pass unchanged before one corruption.
Validated copies retire; changed bytes/recipes and all process receipts remain.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'AGENTS.md').is_file() and (p/'surface/vive').is_file())
HERE = 'surface/tests/context/installed-refresh/'
PUBLIC = HERE+'audit_controls.py'
PRIMARY = 'runs/primary-normal-02/'
IO = 'runs/io-normal-01/'
AP = 'runs/ap-normal-01/'
PRODUCER = '6494e23db72c2f7cc274e724eb6345403727a23a'
MAX_FILES, MAX_BYTES = 4096, 64*1024*1024
PLAN = [
    ('C01-missing-producer', 'Remove the saved producing check.py, retaining its claimed metadata.'),
    ('C02-helper-metadata', 'Increment only the first helper metadata byte count.'),
    ('C03-positive-unknown-key', 'Add a forbidden profile key to one positive request.'),
    ('C04-R02-wrong-provider', 'Offer ordinary provider instead of retained provider for R02.'),
    ('C05-R03-restored-source', 'Replace only R03 Source with the original53 literal lines.'),
    ('C06-S04-no-limit', 'Remove only S04 max_bindings=0 request limits.'),
    ('C07-diagnostic-no-message', 'Remove diagnostic.message from saved R03 reply.'),
    ('C08-diagnostic-bool-line', 'Replace saved R03 diagnostic.line with true.'),
    ('C09-diagnostic-authority', 'Add diagnostic.public_basis=true to saved R03 reply.'),
    ('C10-paired-bundle-argv', 'Point late FIFO command at production bundle in both process/report.'),
    ('C11-paired-cwd', 'Change one primary command cwd in both process/report.'),
    ('C12-IO-unknown-loaded', 'Add an unapproved module to initial FIFO loaded_members.'),
    ('C13-primary-missing-loaded', 'Remove mandatory compiler.model from positive loaded_members.'),
    ('C14-missing-late-hook', 'Remove completed late FIFO hook marker.'),
    ('C15-AP-wrong-member', 'Change a second compiler member in AP01-modules bundle.'),
    ('C16-build-record', 'Append whitespace to saved historical build record.'),
    ('C17-FIFO-inventory', 'Increment one inode only in the raw FIFO inventory.'),
    ('C18-missing-first-failure', 'Replace preserved failed-first-run first_failure with null.'),
]


def need(value, message):
    if not value: raise RuntimeError(message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode()


def read(path):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'duplicate JSON key'); result[key] = value
        return result
    def refuse(_): raise RuntimeError('outside finite all-integer JSON profile')
    return json.loads(regular_bytes(path), object_pairs_hook=pairs, parse_float=refuse, parse_constant=refuse)


def write(path, value):
    path.write_bytes(json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False).encode()+b'\n')


def same(actual, expected, message):
    need(wire(actual) == wire(expected), message)


def regular_bytes(path):
    # No FIFO is read or copied, even if a directory entry changes after lstat.
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as stream:
        info = os.fstat(stream.fileno())
        need(stat.S_ISREG(info.st_mode) and info.st_size <= MAX_BYTES, 'nonregular/oversized evidence')
        raw = stream.read(MAX_BYTES+1)
    need(len(raw) <= MAX_BYTES, 'evidence file budget'); return raw


def inventory(root):
    need(root.resolve(strict=True) == root and stat.S_ISDIR(root.lstat().st_mode), 'canonical regular corpus directory required')
    rows = []; total = 0
    for parent, directories, files in os.walk(root, followlinks=False):
        for name in directories:
            need(stat.S_ISDIR((Path(parent)/name).lstat().st_mode), 'symlink/nonregular corpus directory')
        for name in files:
            path = Path(parent)/name; info = path.lstat()
            need(stat.S_ISREG(info.st_mode), 'corpus must contain only regular files/directories')
            raw = regular_bytes(path); total += len(raw)
            rows.append(dict(path=path.relative_to(root).as_posix(), bytes=len(raw), blob=blob(raw), mode=stat.S_IMODE(info.st_mode)))
            need(len(rows) <= MAX_FILES and total <= MAX_BYTES, 'corpus inventory budget')
    need(rows, 'empty corpus'); return sorted(rows, key=lambda row: row['path'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-revision', required=True, help='full promoted controls revision; must equal clean HEAD')
    parser.add_argument('--audit-revision', required=True, help='full committed complete auditor revision; includes special_audit.py')
    parser.add_argument('--audit-status', required=True, help='exact successful status independently reviewed in selected audit.py')
    for name in ('root', 'output'): parser.add_argument('--'+name, required=True, type=Path)
    args = parser.parse_args()
    need(sys.flags.optimize in (0,1), 'normal/-O only')
    need(Path(__file__).resolve() == ROOT/PUBLIC, 'promote and commit reviewed controls first')
    need(all(re.fullmatch('[0-9a-f]{40}', pin) is not None for pin in (args.source_revision,args.audit_revision)), 'full immutable Git revisions required')
    need(args.audit_status.startswith('passed-offline-'), 'explicit complete-auditor successful status required')
    source, out = args.root.absolute(), args.output.absolute()
    need(source.resolve(strict=True) == source and out.resolve() == out, 'canonical input/output paths required')
    need(out.is_relative_to(Path('/tmp')) and out != Path('/tmp') and not out.exists(), 'fresh owned /tmp task output required')
    need(not out.is_relative_to(source) and not source.is_relative_to(out), 'separate read-only input and output required')
    out.mkdir(mode=0o700); tools = out/'auditor'; tools.mkdir()
    report = dict(status='running', source_revision=args.source_revision, audit_revision=args.audit_revision,
        expected_audit_status=args.audit_status, python_optimize=sys.flags.optimize, argv=sys.argv,
        input_root=str(source), plan=[label for label,_ in PLAN], cases=[], first_failure=None,
        scope='18 saved-reader corruption controls; unchanged baseline before each. No compiler, worker, query, build or native application execution.')
    current = 'setup'; protected = {}
    def save(): write(out/'report.json', report)
    def git(*words):
        result = subprocess.run(['git',*words], cwd=ROOT, capture_output=True, timeout=60, check=True)
        need(not result.stderr, 'Git source read diagnostics'); return result.stdout
    def guard():
        same(git('rev-parse','HEAD').decode().strip(), args.source_revision, 'HEAD changed')
        need(not git('status','--porcelain','--untracked-files=normal'), 'dirty producing checkout')
        for path, raw in protected.items(): need(regular_bytes(path) == raw, 'pinned runner/auditor bytes changed')
    save()
    try:
        guard(); own = git('show',args.source_revision+':'+PUBLIC)
        need(regular_bytes(ROOT/PUBLIC) == own, 'executed controls differ from producing source')
        (out/'controls.py').write_bytes(own); protected[ROOT/PUBLIC] = own; protected[out/'controls.py'] = own
        report['auditor_sources'] = []
        for name in ('audit.py','special_audit.py'):
            raw = git('show',args.audit_revision+':'+HERE+name)
            (tools/name).write_bytes(raw); protected[tools/name] = raw
            report['auditor_sources'].append(dict(git=args.audit_revision,path=HERE+name,blob=blob(raw),bytes=len(raw)))
        original = inventory(source)
        report['input_inventory'] = dict(files=len(original),bytes=sum(row['bytes'] for row in original),blob=blob(wire(original)))
        write(out/'input-inventory.json',original); save()
        # -I removes checkout/script-directory imports. Explicitly add only the
        # fresh two-file auditor directory, never the mutable checkout.
        launcher = ('import runpy,sys; sys.path.insert(0,sys.argv.pop(1)); '
                    "sys.argv[0]=sys.argv.pop(1); runpy.run_path(sys.argv[0],run_name='__main__')")
        def invoke(case, label, corpus):
            guard(); directory=case/label; directory.mkdir()
            argv=[sys.executable,'-I','-S','-B',*(['-O'] if sys.flags.optimize else []),'-c',launcher,
                str(tools),str(tools/'audit.py'),'--root',str(corpus),'--output',str(directory/'result.json')]
            actor=dict(label=label,argv=argv,cwd=str(tools),environment=dict(LC_ALL='C',TZ='UTC'),outcome='attempted')
            write(directory/'process.json',actor)
            try:
                result=subprocess.run(argv,cwd=tools,env=actor['environment'],capture_output=True,timeout=180)
            except BaseException as error:
                for key in ('stdout','stderr'):
                    raw=getattr(error,key,None) or b''; (directory/(key+'.bin')).write_bytes(raw.encode() if type(raw) is str else raw)
                actor['outcome']=type(error).__name__;write(directory/'process.json',actor);raise
            (directory/'stdout.bin').write_bytes(result.stdout);(directory/'stderr.bin').write_bytes(result.stderr)
            actor.update(outcome='completed',returncode=result.returncode,stdout_bytes=len(result.stdout),stderr_bytes=len(result.stderr))
            write(directory/'process.json',actor);guard();return result,directory
        for label, recipe in PLAN:
            current=label;guard();same(inventory(source),original,'original corpus changed')
            case=out/label;case.mkdir();corpus=case/'corpus';corpus.mkdir()
            row=dict(id=label,recipe=recipe,status='copying',changes=[],copy_retired=False)
            report['cases'].append(row);save()
            for item in original:
                relative=item['path'];raw=regular_bytes(source/relative)
                same([blob(raw),len(raw)],[item['blob'],item['bytes']],'input changed while copying')
                target=corpus/relative;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(raw);target.chmod(item['mode'])
            same(inventory(corpus),original,'owned copy differs')
            baseline,directory=invoke(case,'baseline',corpus)
            need(baseline.returncode == 0 and not baseline.stdout and not baseline.stderr,'unchanged complete audit failed')
            same(read(directory/'result.json')['status'],args.audit_status,'wrong complete baseline status')
            same(inventory(corpus),original,'baseline reader changed corpus')
            row['baseline']='passed';row['status']='mutating';save()
            evidence=case/'mutations';evidence.mkdir()
            def change(relative, after):
                path=corpus/relative;before=regular_bytes(path)
                need(after is None or type(after) is bytes and after != before,'mutation did not change bytes')
                index=len(row['changes']);(evidence/(str(index)+'.before')).write_bytes(before)
                if after is None:path.unlink()
                else:path.write_bytes(after);(evidence/(str(index)+'.after')).write_bytes(after)
                row['changes'].append(dict(path=relative,before=dict(blob=blob(before),bytes=len(before)),
                    after=None if after is None else dict(blob=blob(after),bytes=len(after)),evidence=str(index)))
                write(case/'mutation.json',dict(id=label,recipe=recipe,changes=row['changes']));save()
            def edit(relative, alter):
                value=read(corpus/relative);alter(value);change(relative,json.dumps(value,sort_keys=True,indent=2,ensure_ascii=False,allow_nan=False).encode()+b'\n')
            def actor_record(run,name):
                report_path=run+'report.json';report_value=read(corpus/report_path)
                selected=[item for item in report_value['actors'] if item['label']==name]
                need(len(selected)==1,'actor label not unique');return report_path,report_value,selected[0]
            def reply_fault(run,name,alter):
                report_path,report_value,actor=actor_record(run,name)
                process_path=run+name+'/process.json';process=read(corpus/process_path)
                path=run+name+'/stdout.bin';raw=regular_bytes(corpus/path);value=read(corpus/path)
                same([actor['stdout_bytes'],process['stdout_bytes']],[len(raw),len(raw)],'original reply byte counts inconsistent')
                alter(value);updated=wire(value)+b'\n';change(path,updated)
                actor['stdout_bytes']=len(updated);process['stdout_bytes']=len(updated)
                # Only these duplicated mechanical lengths are repaired.
                change(process_path,json.dumps(process,sort_keys=True,indent=2).encode()+b'\n')
                change(report_path,json.dumps(report_value,sort_keys=True,indent=2).encode()+b'\n')
            def paired(run,name,key,alter):
                report_path,report_value,actor=actor_record(run,name)
                process_path=run+name+'/process.json';process=read(corpus/process_path)
                same(actor[key],process[key],'original paired metadata differs')
                updated=alter(actor[key]);actor[key]=updated;process[key]=updated
                change(process_path,json.dumps(process,sort_keys=True,indent=2).encode()+b'\n')
                change(report_path,json.dumps(report_value,sort_keys=True,indent=2).encode()+b'\n')
            if label=='C01-missing-producer':
                change(PRIMARY+'used-source/'+PRODUCER+'/'+HERE+'check.py',None)
            elif label=='C02-helper-metadata':
                edit(PRIMARY+'report.json',lambda value:value['helper_objects'][0].__setitem__('bytes',value['helper_objects'][0]['bytes']+1))
            elif label=='C03-positive-unknown-key':
                edit(PRIMARY+'ordinary-A01/request.json',lambda value:value.__setitem__('profile','captured-source-provider-bridge-regular-io-r3/1'))
            elif label=='C04-R02-wrong-provider':
                def wrong_provider(value):
                    need(value['provider'].endswith('/providers/retained.vive'),'R02 not retained baseline')
                    value['provider']=value['provider'][:-len('retained.vive')]+'ordinary.vive'
                edit(PRIMARY+'R02/request.json',wrong_provider)
            elif label=='C05-R03-restored-source':
                raw=regular_bytes(corpus/(PRIMARY+'source-oracle.json'))
                need(blob(raw)=='3857e3ecd3d5bc88ff81efbd748c2cdad16d137f','wrong original literal oracle')
                lines=read(corpus/(PRIMARY+'source-oracle.json'))['fixtures']['client.vive'];same(len(lines),53,'not original53 lines')
                change(PRIMARY+'R03/client.vive',('\n'.join(lines)+'\n').encode())
            elif label=='C06-S04-no-limit':
                def remove_limit(value):same(value['limits'],dict(max_bindings=0),'wrong S04 baseline');del value['limits']
                edit(PRIMARY+'S04-real-lowered-budget/request.json',remove_limit)
            elif label=='C07-diagnostic-no-message':
                reply_fault(PRIMARY,'R03',lambda value:value['result']['diagnostic'].pop('message'))
            elif label=='C08-diagnostic-bool-line':
                reply_fault(PRIMARY,'R03',lambda value:value['result']['diagnostic'].__setitem__('line',True))
            elif label=='C09-diagnostic-authority':
                reply_fault(PRIMARY,'R03',lambda value:value['result']['diagnostic'].__setitem__('public_basis',True))
            elif label=='C10-paired-bundle-argv':
                def wrong_bundle(argv):
                    need(argv[-2].endswith('/test-variant/bundle.json'),'wrong late bundle baseline')
                    return [*argv[:-2],argv[-2][:-len('test-variant/bundle.json')]+'installation/bundle.json',argv[-1]]
                paired(IO,'IO02-late-FIFO','argv',wrong_bundle)
            elif label=='C11-paired-cwd':
                paired(PRIMARY,'ordinary-A02','cwd',lambda value:value+'/wrong-cwd')
            elif label=='C12-IO-unknown-loaded':
                reply_fault(IO,'IO01-initial-FIFO',lambda value:value.__setitem__('loaded_members',sorted([*value['loaded_members'],'surface.tools.unapproved'])))
            elif label=='C13-primary-missing-loaded':
                reply_fault(PRIMARY,'ordinary-A01',lambda value:value['loaded_members'].remove('surface.compiler.model'))
            elif label=='C14-missing-late-hook':
                change(IO+'late-source/fifo-hook.json',None)
            elif label=='C15-AP-wrong-member':
                def wrong_member(value):
                    members=[item for item in value['members'] if item['module']=='surface.compiler.count_iteration']
                    need(len(members)==1,'AP alternate member not unique');member=members[0]
                    raw=base64.b64decode(member['source_b64'],validate=True)
                    member['source_b64']=base64.b64encode(raw+b'\n# offline receipt corruption\n').decode('ascii')
                edit(AP+'variants/AP01-modules/bundle.json',wrong_member)
            elif label=='C16-build-record':
                path=PRIMARY+'build-record.json';change(path,regular_bytes(corpus/path)+b'\n')
            elif label=='C17-FIFO-inventory':
                edit('special-files.json',lambda value:value[0].__setitem__('inode',value[0]['inode']+1))
            elif label=='C18-missing-first-failure':
                def remove_first(value):need(type(value['first_failure']) is dict,'missing first-failure baseline');value['first_failure']=None
                edit('runs/primary-normal-01/report.json',remove_first)
            else:raise RuntimeError('unimplemented preregistered control')
            need(row['changes'],'empty corruption');row['status']='auditing-corruption';save()
            rejected,directory=invoke(case,'corrupt',corpus)
            need(rejected.returncode==1 and not rejected.stdout and not (directory/'result.json').exists(), 'corruption accepted or unexpected process outcome')
            last=rejected.stderr.decode('utf-8',errors='replace').splitlines()
            need(last and re.match(r'^(ValueError|FileNotFoundError): ',last[-1]) is not None,
                'unexpected auditor crash is not a qualified refusal')
            row.update(status='rejected',reader_failure=last[-1],corrupt_inventory_blob=blob(wire(inventory(corpus))))
            # Remove only this completed owned copy, never original/shared data.
            need(corpus == case/'corpus' and corpus.resolve(strict=True)==corpus and corpus.is_relative_to(out),'unsafe copy retirement')
            shutil.rmtree(corpus);row['copy_retired']=True;save();guard()
        same([row['id'] for row in report['cases']],[label for label,_ in PLAN],'incomplete control plan')
        need(all(row['baseline']=='passed' and row['status']=='rejected' and row['copy_retired'] is True for row in report['cases']),'unqualified control')
        same(inventory(source),original,'original input changed');guard()
        report.update(status='passed-installed-refresh-offline-audit-corruption-controls',controls=18,unchanged_baselines=18,reader_processes=36,
            execution='Saved-reader checks only; no worker/Source/Core/native replay. Reconstruct retired case copies from original corpus and retained ordered before/after mutations.')
    except BaseException as error:
        report.update(status='failed',first_failure=dict(stage=current,type=type(error).__name__,message=str(error)))
        raise
    finally:save()


if __name__=='__main__':main()
