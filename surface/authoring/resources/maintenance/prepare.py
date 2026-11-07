"""Prepared bounded maintenance context with explicit host-selected profiles."""
import argparse
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
from types import SimpleNamespace

sys.dont_write_bytecode=True
ROOT=next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
PUBLIC='surface/authoring/resources/maintenance/'
FOCUS='surface/tests/context/focused-edits/'
ADIR='surface/authoring/count-resource/'
OLD='surface/tests/resources/count-iteration/'
SCOPES=OLD+'scopes/'
BUILD_APPROVAL='e4d45d7ebb4b3acfb9e98a5c4489e60598555f0e'
SOURCE='6a7f3830568132c2a3f2b62048d32d1a43cfe4a6'
CORE_REVIEW_GIT='4b67137d0de787cd0da14a52b8a7730a87bc94ec'
CORE_REVIEW_PATH='surface/tests/count-iteration/bytes/core-review.json'
REVIEWED_CORE_TREE='9d64609c6ddfbd38352102d34a30b1ba3efd5ccc'
CORE_DOCS=[
    dict(path='core/spec/SPEC.html',before='ece5c29f3d98a3bc5ef7d2c707ca67302823d2bc',after='748e056169576a57695c7ea5c5f50f888286a28e'),
    dict(path='core/spec/SPEC.md',before='4ee55ff083ee78221fac0a158af86bac85ae969f',after='55dd5ea1416cd636f634f02ef46e2dad76a9f923')]
INTAKE_GIT='660dbef240da19755b0a22e01c3963dcea253f47'
INTAKE_PATH=PUBLIC+'core-intake.json'
INTAKE_TREE='4b109a5c2881b77bc8ac58e97ef00dac31bf89aa'
HASH_INTAKE_GIT='4ad48dd2cdc76c966db713b08e0e46e1418a125e'
HASH_INTAKE_PATH=PUBLIC+'core-intake-8ed.json'
HASH_INTAKE_TREE='56e53441d3b3ba51bb06c560f17160ddf6eeb3c1'
SORT_INTAKE_GIT='3309656da96dcd77b4dcd504924212d0de5d3091'
SORT_INTAKE_PATH=PUBLIC+'core-intake-e497.json'
SORT_INTAKE_TREE='f168951166db44235400b46ecc0c6372ec14b911'


def need(v,m):
    if not v:raise ValueError(m)


def git(*args):
    done=subprocess.run(['git',*args],cwd=ROOT,capture_output=True,timeout=60)
    need(done.returncode==0 and not done.stderr,'read-only Git failed')
    return done.stdout


def load(path,name,revision):
    raw=path.read_bytes();need(raw==git('show',revision+':'+path.relative_to(ROOT).as_posix()),'helper differs from frozen source')
    need(name not in sys.modules and path.resolve()==path,'unsafe/reused helper')
    module=importlib.util.module_from_spec(importlib.util.spec_from_file_location(name,path));sys.modules[name]=module
    exec(compile(raw,str(path),'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__)
    return module


def collection_correspondence(r,grader,revision,profile):
    need(profile=='e05','collection correspondence is E05-only')
    current=git('rev-parse',revision+':core').decode().strip()
    if current==INTAKE_TREE:
        selected_git,selected_path,count=INTAKE_GIT,INTAKE_PATH,22
    elif current==HASH_INTAKE_TREE:
        selected_git,selected_path,count=HASH_INTAKE_GIT,HASH_INTAKE_PATH,31
    else:
        need(current==SORT_INTAKE_TREE,'unreviewed collection Core tree')
        selected_git,selected_path,count=SORT_INTAKE_GIT,SORT_INTAKE_PATH,33
    raw=git('show',selected_git+':'+selected_path)
    review=json.loads(raw)
    need(review['schema']=='E05-Core-source-correspondence/1' and
         review['status']=='Root-approved-exact-intake-not-fresh-build' and
         review['profile']=='fixed-typed-Reader-provider-no-imports',
         'fixed collection intake envelope differs')
    need((review['actual_build_revision'],review['actual_build_core_tree'],
          review['actual_build_approval_git'],review['reviewed_core_tree'])==
         (grader.BUILD,grader.TREE,BUILD_APPROVAL,current),
         'collection intake build correspondence differs')
    need(review['provider_closures'][0]['blob']==grader.PROVIDER and
         review['provider_closures'][0]['imports']==[],
         'collection intake Reader closure differs')
    rows=review['changed_paths']
    need(len(rows)==count and git('diff','--name-only','--no-renames',grader.BUILD,
         revision,'--','core').decode().splitlines()==[row['path'] for row in rows],
         'collection intake changed paths differ')
    for row in rows:
        for pin,key in ((grader.BUILD,'before'),(revision,'after')):
            need(git('rev-parse',pin+':'+row['path']).decode().strip()==row[key] and
                 git('ls-tree',pin,'--',row['path']).decode().split()[0]==row[key+'_mode'],
                 'collection intake path/blob/mode differs: '+row['path'])
    inputs=review['unchanged_compiler_runtime_tool_build_and_embedded_inputs']
    need(len(inputs)==16,'collection intake critical input inventory differs')
    for row in inputs:
        need(row['before']==row['after']==
             git('rev-parse',grader.BUILD+':'+row['path']).decode().strip()==
             git('rev-parse',revision+':'+row['path']).decode().strip(),
             'collection intake compiler/runtime/build input differs: '+row['path'])
    r.retain(r.out/'Core-collection-review.json',raw.decode('utf-8'),
             role='fixed-Root-collection-source-correspondence')
    return dict(basis='fixed-collection-source-review',actual_build_revision=grader.BUILD,
        actual_build_core_tree=grader.TREE,current_core_tree=current,
        review_git=selected_git,review_path=selected_path,
        profile=profile,changed_paths=rows,unchanged_inputs=inputs,fresh_build=False)


def core_correspondence(r,grader,revision,profile='e05'):
    current=git('rev-parse',revision+':core').decode().strip()
    if current in (INTAKE_TREE,HASH_INTAKE_TREE,SORT_INTAKE_TREE):
        return collection_correspondence(r,grader,revision,profile)
    record=dict(actual_build_revision=grader.BUILD,actual_build_core_tree=grader.TREE,
                current_core_tree=current)
    if current==grader.TREE:
        record['basis']='exact-build-tree'
        return record
    need(current==REVIEWED_CORE_TREE,'unreviewed current Core tree')
    raw=git('show',CORE_REVIEW_GIT+':'+CORE_REVIEW_PATH)
    expected=dict(schema='count-bytes-core-docs-review/1',build_approval_git=BUILD_APPROVAL,
                  build_revision=grader.BUILD,build_core_tree=grader.TREE,
                  reviewed_core_tree=REVIEWED_CORE_TREE,changed_paths=CORE_DOCS)
    need(json.loads(raw)['correspondence']==expected,'fixed Core editorial review differs')
    need(git('rev-parse',grader.BUILD+':core').decode().strip()==grader.TREE,
         'actual build tree pin differs')
    paths=git('diff','--name-only','--no-renames',grader.BUILD,revision,'--','core').decode().splitlines()
    need(paths==[row['path'] for row in CORE_DOCS],'Core delta exceeds two reviewed docs')
    for row in CORE_DOCS:
        for pin,key in ((grader.BUILD,'before'),(revision,'after')):
            need(git('rev-parse',pin+':'+row['path']).decode().strip()==row[key],
                 'Core editorial blob differs: '+row['path'])
    r.retain(r.out/'Core-editorial-review.json',raw.decode('utf-8'),
             role='fixed-Root-editorial-correspondence')
    record.update(basis='fixed-two-doc-editorial-review',review_git=CORE_REVIEW_GIT,
                  review_path=CORE_REVIEW_PATH,changed_paths=CORE_DOCS)
    return record


def prepare(args):
    profile=getattr(args,'profile','e05')
    need(profile in ('e05','using-keep','using-replace'),'unknown Root-host grading profile')
    need(git('rev-parse','HEAD').decode().strip()==args.source_revision,'wrong producing HEAD')
    need(git('status','--porcelain','--untracked-files=normal')==b'','dirty producing checkout')
    paths=dict(focus=FOCUS+'runtime.py',latch='surface/tests/count-iteration/latch/runtime.py',
        positive=ADIR+'runtime.py',codec=SCOPES+'runtime_codecs.py',abi=OLD+'contract.py',
        contract=FOCUS+'core-controls/check.py',process='surface/tests/cross_layer/processes.py',
        prerequisites=SCOPES+'runtime_prerequisites.py',transport_gate=SCOPES+'transport/check.py',
        grader=PUBLIC+'grader.py')
    h={key:load(ROOT/path,'_e05_'+key,args.source_revision) for key,path in paths.items()}
    focus=h['focus'];positive=h['positive'];rt=positive.rt;grader=h['grader'];Base=h['latch'].receiver_class(positive)
    Existing=focus.receiver_class(h['latch'],positive,h['codec'],h['abi'],h['prerequisites'],h['transport_gate'],h['contract'])
    class Receiver(Base):
        receipt=Existing.receipt
        frozen=Existing.frozen
        def guard(self,label):
            super().guard(label)
            need(git('status','--porcelain','--untracked-files=normal')==b'','dirty grading dependency')
            for path,record in self.actual_elfs.items():
                s=path.lstat();need(path.resolve()==path and stat.S_ISREG(s.st_mode),'redirected Core ELF')
                rt.same([s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode],record['identity'],'Core ELF changed')
    tools=dict(python=rt.executable(sys.executable),lake=rt.executable(args.lake),
        lean=rt.executable(str(Path(args.lake).parent/'lean')),cc=rt.executable('/usr/sbin/clang'))
    contract=grader.PROFILES[profile]
    args.phase=contract['phase'];args.fixture_revision=SOURCE if profile=='e05' else grader.USING_CASES_GIT
    args.core_tools_built_from=grader.BUILD
    r=Receiver(args,tools,h['process'],h['abi']);r.actual_elfs={}
    r.data.update(format=contract['prepared'],scope='Actual ab2 tools; ordinary transitive imports/OS/compiler remain trusted. No old setup/main/plan called.',helper_sources=paths,actual_Core_build=grader.BUILD,Core_tree=grader.TREE,external_receipts=[])
    if profile!='e05':r.data['grading_profile']=profile
    for path in [*paths.values(),PUBLIC+'prepare.py',h['latch'].OLD,h['latch'].REFERENCE,ADIR+'adapters.py',OLD+'reference.py']:
        r.bind(args.source_revision,path)
    correspondence=core_correspondence(r,grader,args.source_revision,profile)
    r.data.update(current_Core_tree=correspondence['current_core_tree'],
                  Core_correspondence=correspondence)
    approval=json.loads(git('show',BUILD_APPROVAL+':'+FOCUS+'facts/ordinary-build-approval.json'))
    r.retain(r.out/'build-approval.json',json.dumps(approval,indent=2)+'\n',role='Root-selected-build-approval')
    build=r.receipt(Path(args.build_report),'actual-ab2-build.json');need(focus.blob(Path(args.build_report).read_bytes())==approval['build']['report_blob'],'unapproved actual build receipt')
    rt.same([build[k] for k in ('revision','core_tree','status','exit_code')],[grader.BUILD,grader.TREE,'passed',0],'build correspondence')
    rt.same(build['tool_artifacts'],approval['build']['tool_artifacts'],'different actual ELF objects')
    for name,expected in zip(('vive','declarations','nativeC'),build['tool_artifacts']):
        path=ROOT/'core/.lake/build/bin'/name;rt.same(focus.elf(path),expected,'actual tool differs from build');r.actual_elfs[path]=expected
    packet=rt.decode(r.frozen(SOURCE,FOCUS+'cases.json','1fa1e9faa0b865c57f7440c22649c31ccf6c75df'))
    p=packet['original_histories'];originals=rt.decode(r.frozen(p['git'],p['path'],p['blob']))
    using_cases=None
    if profile!='e05':
        using_cases=rt.decode(r.frozen(grader.USING_CASES_GIT,grader.USING_CASES_PATH,grader.USING_CASES_BLOB))
        r.bind(args.source_revision,grader.USING_CASES_PATH)
        need(focus.blob((ROOT/grader.USING_CASES_PATH).read_bytes())==grader.USING_CASES_BLOB,
             'current using cases differ from independently frozen packet')
    provider=Path(args.candidate).parent/'provider.vive';need(provider.resolve()==provider,'noncanonical provider')
    p=packet['provider'];provider_text=r.frozen(p['git'],p['path'],p['blob']);rt.same(r.regular(provider),provider_text,'wrong staged declaring Reader');r.protected[provider]=provider_text
    for path in (ADIR+'adapters.py',OLD+'reference.py'):
        r.retain(r.out/'adapter-tree'/path,r.frozen(focus.ADAPTER,path),role='qualified-raw-leaf-helper')
    adapter=focus.load(r.out/'adapter-tree'/ADIR/'adapters.py','_e05_adapter')
    need(Path(adapter._legacy.__file__).resolve()==r.out/'adapter-tree'/OLD/'reference.py','wrong nested raw-leaf helper')
    reader_path=ROOT/'.local/object-model-research/count-resource-adapter-runtime-02/report.json'
    transport_path=ROOT/'.local/object-model-research/r2-transport-01/report.json'
    for path,expected in [(reader_path,'7e6f2b98b099dfd50b73e3fd4e8b9c6ec6b45669'),(transport_path,'d39e08c1e746bd6e37398e13503ea8e2f7b9c302')]:
        need(focus.blob(path.read_bytes())==expected,'Root-selected historical prerequisite differs')
    h['prerequisites'].reader(r.receipt(reader_path,'Reader-qualified.json'),positive,adapter,ROOT)
    h['prerequisites'].transport(r.receipt(transport_path,'Result2-qualified.json'),h['transport_gate'],ROOT)
    transport=r.out/'transport/result.c';r.retain(transport,r.frozen(focus.TRANSPORT,SCOPES+'transport/result.c','94a05e098292bfd908679dcb59350cf491fa7280'),role='qualified-Result2-transport')
    observer=r.out/'observer-tree'/ADIR/'observer.c'
    for path in (ADIR+'observer.c',OLD+'observer.c'):
        r.retain(r.out/'observer-tree'/path,r.frozen(focus.ADAPTER,path),role='qualified-physical-observer')
    environment={k:os.environ[k] for k in ('PATH','HOME','LANG','LD_LIBRARY_PATH','TMPDIR') if k in os.environ}
    environment.update(PATH=str(Path(tools['lake']).parent)+':/usr/sbin:/usr/bin:/bin',LC_ALL='C.UTF-8',TZ='UTC',PYTHONDONTWRITEBYTECODE='1')
    c=SimpleNamespace(r=r,root=ROOT,core=ROOT/'core/.lake/build/bin',tools=tools,environment=environment,
        build_revision=grader.BUILD,core_tree=grader.TREE,
        current_core_tree=correspondence['current_core_tree'],
        core_correspondence=correspondence,provider=provider,packet=packet,originals=originals,
        focus=focus,rt=rt,codec=h['codec'],abi=h['abi'],contract=h['contract'],positive=positive,
        adapter=adapter,observer=observer,transport=transport,reference=ROOT/h['latch'].REFERENCE,process=h['process'],grader=grader,
        grading_profile=profile,using_cases=using_cases)
    # Compare every selected literal against the separately frozen seven-case
    # packet before the first Source/Core/Reference/native target can launch.
    if profile!='e05':
        rows=grader.selected_rows(c)
        r.retain(r.out/'using-selected-literals.json',json.dumps(rows,sort_keys=True)+'\n',role='independently-recounted-seven-literals')
        r.data['independent_cases']=dict(git=grader.USING_CASES_GIT,path=grader.USING_CASES_PATH,blob=grader.USING_CASES_BLOB)
    r.guard('prepared');r.save();return c


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source-revision',required=True);p.add_argument('--lake',required=True)
    p.add_argument('--build-report',required=True,type=Path);p.add_argument('--candidate',required=True,type=Path)
    p.add_argument('--candidate-snapshot',required=True,type=Path);p.add_argument('--language',choices=('surface','core'),required=True)
    p.add_argument('--profile',choices=('e05','using-keep','using-replace'),default='e05',
                   help='Root-host choice only; never inferred from candidate source, name or policy spelling')
    p.add_argument('--artifacts',required=True,type=Path);args=p.parse_args()
    need(Path(__file__).resolve()==ROOT/PUBLIC/'prepare.py','promote/freeze reviewed source first')
    c=None
    try:
        c=prepare(args);snapshot=json.loads(args.candidate_snapshot.read_bytes())
        need(args.candidate_snapshot.is_absolute() and args.candidate_snapshot.resolve()==args.candidate_snapshot,'canonical snapshot path required')
        c.r.protected[args.candidate_snapshot]=args.candidate_snapshot.read_text()
        result=c.grader.grade_prepared(c,args.language,args.candidate,snapshot)
        for path,expected in c.r.actual_elfs.items():c.rt.same(c.focus.elf(path),expected,'final actual ELF object changed')
        c.r.data['final_ELF_objects_rechecked']=True;c.r.save();print(result['status'])
        return 0 if result['status']==c.grader.PROFILES[args.profile]['accepted'] else 2
    except BaseException as error:
        if c is not None:
            c.r.fail(error,'outer-preparation-or-final-tool-check')
            c.r.data['status']=c.grader.PROFILES[args.profile]['failed'];c.r.save()
        elif args.artifacts.is_dir():
            path=args.artifacts/'report.json'
            record=json.loads(path.read_bytes()) if path.exists() else {}
            failure=dict(stage='preparation',type=type(error).__name__,message=str(error))
            if record.get('first_failure') is None:record['first_failure']=failure
            record.setdefault('failures',[]).append(failure)
            record['status']={'e05':'failed-E05-preparation','using-keep':'failed-using-count-keep-preparation',
                              'using-replace':'failed-using-count-replace-preparation'}[args.profile]
            path.write_text(json.dumps(record,indent=2)+'\n')
        raise


if __name__=='__main__':raise SystemExit(main())
