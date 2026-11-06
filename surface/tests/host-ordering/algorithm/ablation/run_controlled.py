#!/usr/bin/env python3
"""Replay controlled policy fixtures after a matching complete Main36 checkpoint."""
import argparse
from importlib import import_module
import json
import os
from pathlib import Path
import re
import shutil
import stat
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

c = import_module('surface.tests.host-ordering.algorithm.ablation.contracts')
e = import_module('surface.tests.host-ordering.algorithm.ablation.controlled_evidence')
support = import_module('surface.tests.host-ordering.algorithm.run_algorithm')
journal_api = import_module('surface.tests.host-ordering.algorithm.run_controlled')
retirement = import_module('surface.tests.host-ordering.algorithm.run_comparison')
require, same, decode = e.require, e.same, e.decode


def read_exact(path):
    text = support.read_regular(path)
    require(path.read_bytes()==text.encode('utf-8'),'UTF-8/newline bytes changed: '+str(path))
    return text


def verify_main_files(receipt):
    """Read the prior retained inputs/artifacts; outputs were already retired."""
    root = ROOT / receipt['artifacts_relative']
    def prior_path(value):
        path = Path(value.replace('$RUN_ROOT',str(root)).replace('$VIVE_ROOT',str(ROOT)))
        require(path.is_absolute() and path.resolve()==path,'prior file path changed resolution')
        return path
    states = list(receipt['protection'].items())
    for artifact in receipt['artifacts']:
        states += [(row['canonical'],row) for row in artifact['files'].values()]
    for name,state in states:
        path=prior_path(name)
        same(format(stat.S_IMODE(path.lstat().st_mode),'04o'),state['mode'],'prior file mode changed')
        text=read_exact(path).replace(str(root),'$RUN_ROOT').replace(str(ROOT),'$VIVE_ROOT')
        same(text,state['text'],'prior retained file changed')
    for arm in receipt['source_files']:
        directory=root/'sources'/arm['arm']
        require(directory.resolve()==directory and stat.S_ISDIR(directory.lstat().st_mode),'prior source directory changed')
        same(sorted(p.name for p in directory.iterdir()),sorted(r['logical'] for r in arm['files']),'prior source inventory changed')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--main-report', type=Path, required=True, help='Retained uncompressed Main36 report.json')
    parser.add_argument('--lake', required=True)
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args(argv)
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from), 'use the full actual Core build revision')
    out = args.artifacts.resolve()
    require(out.is_relative_to(ROOT/'.local/object-model-research') and out != ROOT/'.local/object-model-research',
            'use a fresh owned ignored output directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(native_backend="c", format='host-ordering-ablation-controlled-1',status='running',commands=[],git_commands=[],
        artifacts=[],cleanup=[],source_files=[],source_objects={},freezes=[],
        artifacts_relative=out.relative_to(ROOT).as_posix(),artifacts_verified=False,
        recovered_bytes=0,recovered_allocated_bytes=0,remaining_outputs=[],source_execution=False,
        reference_execution=False,native_execution=False,
        environment=dict(VIVE_LOOP_PROFILE=os.environ.get('VIVE_LOOP_PROFILE'),RUSTUP_AUTO_INSTALL='0'),
        fixtures=[], main_prerequisite=None,
        limits='Thirteen diagnostic policy histories in six arms and one separate unchanged Count companion, '
               'two styles. Main36 is a validated separate prerequisite, never new observations here. '
               'False projection fixtures do not establish provider purity or getter-call traces. '
               'No misuse/editor/tokenizer/performance/deployment/whole-agent qualification.')
    env = {**os.environ,'RUSTUP_AUTO_INSTALL':'0'}
    owned, artifacts, protected_paths = [], {}, {}
    frozen = None
    main_receipt = None
    main_text = None
    interrupted = None
    result = 1

    def norm(value):
        return str(value).replace(str(out),'$RUN_ROOT').replace(str(ROOT),'$VIVE_ROOT')
    def normalized(value):
        return decode(norm(json.dumps(value)))
    journal = journal_api.CheckpointJournal(out,report,normalized)
    def save():
        journal.checkpoint(report)
        journal.progress(report)
    def git(*args):
        row = dict(label='git-'+str(len(report['git_commands'])),argv=list(map(norm,['git',*args])),cwd='$VIVE_ROOT')
        report['git_commands'].append(row)
        save()
        try:
            p = run_process(['git',*args],cwd=ROOT,timeout=30,env=env)
        except BaseException as error:
            row.update(outcome=type(error).__name__,stdout=norm(getattr(error,'stdout','') or ''),
                       stderr=norm(getattr(error,'stderr','') or ''))
            save()
            raise
        row.update(returncode=p.returncode,stdout=norm(p.stdout),stderr=norm(p.stderr))
        save()
        require(p.returncode==0 and not p.stderr,'Git provenance failed: '+p.stderr)
        return p.stdout
    def initializers():
        return [dict(path=path,present=(ROOT/path).exists() or (ROOT/path).is_symlink()) for path in e.INITIALIZERS]
    def unchanged():
        same(git('rev-parse','HEAD').strip(),report['source_revision'],'HEAD changed during replay')
        same(git('status','--porcelain','--',*e.DEPENDENCIES,*e.INITIALIZERS),'','guarded dependency is dirty')
        require(not any(row['present'] for row in initializers()),'unexpected package initializer')
    def protection():
        source_root=out/'sources'
        require(stat.S_ISDIR(source_root.lstat().st_mode) and source_root.resolve()==source_root,
                'Source root became a symlink or non-directory')
        same(sorted(path.name for path in source_root.iterdir()),sorted([*c.ARM_IDS,'common']),'Source arm inventory changed')
        for record in report['source_files']:
            arm=record['arm']
            directory=source_root/arm
            require(stat.S_ISDIR(directory.lstat().st_mode) and directory.resolve()==directory,
                    'Source module directory changed kind or resolution')
            same(sorted(path.name for path in directory.iterdir()),
                 sorted(row['logical'] for row in record['files']),'Source module inventory changed')
        for fixture in report['fixtures']:
            directory=out/fixture['id']
            require(directory.resolve()==directory and stat.S_ISDIR(directory.lstat().st_mode),'fixture directory changed')
            same(sorted(p.name for p in directory.iterdir()),['provider.vive'],'fixture inventory changed')
        return normalized({name:dict(kind='regular-file',canonical=str(path.resolve()),
            mode=format(stat.S_IMODE(path.lstat().st_mode),'04o'),text=read_exact(path))
            for name,path in protected_paths.items()})
    def artifact_files(directory):
        require(stat.S_ISDIR(directory.lstat().st_mode) and directory.resolve()==directory,
                'artifact directory changed kind or resolution')
        return {name:dict(kind='regular-file',canonical=norm(directory/name),
                    mode=format(stat.S_IMODE((directory/name).lstat().st_mode),'04o'),
                    text=norm(read_exact(directory/name)))
                for name in ('generated.vive','source-map.json','inputs.json','generated.rs','observer.rs')}
    def retire(path, after_label):
        if any(row['path']==norm(path) for row in report['cleanup']):
            return
        require(path in owned and path.parent.resolve().is_relative_to(out),'retirement escaped owned output')
        consumers = retirement.active_consumers(path)
        row = dict(path=norm(path),after_label=after_label,completed_commands=len(report['commands']),
                   active_consumers=consumers,removed=False,absent_after=False,
                   recovered_bytes=0,recovered_allocated_bytes=0)
        if not consumers:
            if path.exists():
                info = path.lstat()
                require(stat.S_ISREG(info.st_mode) and info.st_uid==os.getuid(),'unexpected owned binary kind/owner')
                row['recovered_bytes']=info.st_size
                row['recovered_allocated_bytes']=info.st_blocks*512
                path.unlink()
            row['removed']=True
            row['absent_after']=not path.exists() and not path.is_symlink()
        report['cleanup'].append(row)
        report['recovered_bytes']=sum(r['recovered_bytes'] for r in report['cleanup'])
        report['recovered_allocated_bytes']=sum(r['recovered_allocated_bytes'] for r in report['cleanup'])
        save()
        require(row['removed'] and row['absent_after'],'active output retained; qualification stops')
    def cleanup():
        for path in owned:
            if any(row['path']==norm(path) for row in report['cleanup']):
                continue
            try:
                retire(path,'failure-cleanup')
            except BaseException as error:
                report.setdefault('cleanup_errors',[]).append(type(error).__name__+': '+str(error))
                save()
        report['remaining_outputs']=[norm(path) for path in owned if path.exists() or path.is_symlink()]
        save()
    def actor(spec):
        unchanged()
        args = [arg.replace('$RUN_ROOT',str(out)).replace('$VIVE_ROOT',str(ROOT)) for arg in spec['argv']]
        cwd = spec['cwd'].replace('$VIVE_ROOT',str(ROOT))
        item = spec.get('unit')
        artifact, directory = None, None
        if item:
            directory=out/item['id']
            if spec['kind']=='emit':
                directory.mkdir()
                artifact=dict(id=item['id'])
                artifacts[item['id']]=artifact
                report['artifacts'].append(artifact)
            else:
                artifact=artifacts[item['id']]
            if spec['kind']=='reference':
                artifact['inputs']=e.reference_inputs(item)
                with (directory/'inputs.json').open('x') as stream:
                    stream.write(json.dumps(artifact['inputs'])+'\n')
                report['source_execution']=report['reference_execution']=True
            if spec['kind']=='build':
                same(artifact_files(directory),artifact['files'],'build inputs changed')
                owned.append(Path(args[-1]))
            if spec['kind']=='native':
                report['native_execution']=True
        row=dict(label=spec['label'],argv=spec['argv'],cwd=spec['cwd'],outcome='attempted',
                 protected_before=protection())
        same(row['protected_before'],report['protection'],'protected source changed before actor')
        report['commands'].append(row)
        save()
        try:
            p=run_process(args,cwd=cwd,timeout=spec['timeout'],env=env)
        except BaseException as error:
            row.update(outcome=type(error).__name__,stdout=norm(getattr(error,'stdout','') or ''),
                       stderr=norm(getattr(error,'stderr','') or ''))
            try:
                row['protected_after']=protection()
            except BaseException as capture_error:
                row['protected_after_error']=str(capture_error)
            save()
            raise
        row.pop('outcome')
        row.update(returncode=p.returncode,stdout=norm(p.stdout),stderr=norm(p.stderr))
        save()
        try:
            row['protected_after']=protection()
        except BaseException as capture_error:
            row['protected_after_error']=type(capture_error).__name__+': '+str(capture_error)
            save()
            raise
        save()
        same(row['protected_after'],report['protection'],'actor changed protected sources')
        require(p.returncode==0 and not p.stderr,spec['label']+': '+p.stderr[-3000:])
        kind=spec['kind']
        if kind=='emit':
            artifact.update(core=norm(read_exact(directory/'generated.vive')),
                map=normalized(decode(read_exact(directory/'source-map.json'))))
        elif kind=='snapshot':
            artifact['snapshot']=decode(row['stdout'])
        elif kind=='reference':
            artifact['reference']=decode(row['stdout'])
        elif kind=='export':
            artifact['rust']=row['stdout']
            with (directory/'generated.rs').open('x') as stream:
                stream.write(p.stdout)
            artifact['observer']=e.render_observer(item)
            with (directory/'observer.rs').open('x') as stream:
                stream.write(artifact['observer'])
            artifact['files']=artifact_files(directory)
        e.validate_actor(spec,row,artifact,report,frozen,main_receipt)
        unchanged()
        save()
        if kind=='native' and spec.get('retire_after'):
            retire(Path(args[0]),spec['label'])
        return row['stdout']

    try:
        require(report['environment']['VIVE_LOOP_PROFILE'] is None,'unset VIVE_LOOP_PROFILE')
        report['initializers_before']=initializers()
        report['source_revision']=git('rev-parse','HEAD').strip()
        report['core_tools_built_from']=git('rev-parse','--verify',args.core_tools_built_from+'^{commit}').strip()
        same(report['core_tools_built_from'],args.core_tools_built_from,'Core build resolved elsewhere')
        unchanged()
        same(git('diff',args.core_tools_built_from,report['source_revision'],'--','core'),'','actual Core build is stale')
        same(git('check-ignore',report['artifacts_relative']).strip(),report['artifacts_relative'],'output is not ignored')
        report['source_objects']={path:git('rev-parse',report['source_revision']+':'+path).strip() for path in e.DEPENDENCIES}
        frozen=e.contracts()
        report['contracts']=frozen
        report['separate_cohorts']=dict(e.SEPARATE)
        for path,pin in e.c.receipt_freezes(report).items():
            text=git('show',pin+':'+path)
            same(text,read_exact(ROOT/path),'frozen input changed: '+path)
            report['freezes'].append(dict(path=path,revision=pin))
        report['source_files']=e.source_files(frozen)
        for arm in report['source_files']:
            directory=out/'sources'/arm['arm']
            directory.mkdir(parents=True)
            for source in arm['files']:
                path=directory/source['logical']
                with path.open('x',encoding='utf-8',newline='') as stream:
                    stream.write(source['text'])
                path.chmod(int(source['mode'],8))
                protected_paths[source['canonical']]=path
        report['fixtures']=e.fixtures(frozen,report['artifacts_relative'])
        for fixture in report['fixtures']:
            directory=out/fixture['id']
            directory.mkdir()
            path=directory/'provider.vive'
            with path.open('x',encoding='utf-8',newline='') as stream:
                stream.write(fixture['text'])
            path.chmod(0o644)
            protected_paths[fixture['path']]=path
        for path in e.PROTECTED_ORIGINALS:
            protected_paths['$VIVE_ROOT/'+path]=ROOT/path
        report['protection']=protection()
        paths=[shutil.which(str(value)) for value in (sys.executable,args.lake,args.rustc)]
        require(all(paths),'required Python/Lake/Rust compiler unavailable')
        python,lake,rustc=[Path(path).absolute() for path in paths]
        main_text=read_exact(args.main_report)
        main_receipt=decode(main_text)
        # The sidecar preserves raw prerequisite bytes once, outside journal metadata.
        with (out/'prerequisite-main.json').open('x',encoding='utf-8',newline='') as stream:
            stream.write(main_text)
        report['tools']=dict(python=norm(python),lake=norm(lake),rustc=norm(rustc),target=main_receipt['tools']['target'])
        binding=e.prerequisite(main_receipt,report,frozen)
        verify_main_files(main_receipt)
        report['main_prerequisite']=binding
        save()
        for spec in e.obligations(report,frozen):
            # The three identities must match before any provider actor.
            actor(spec)
        for artifact in report['artifacts']:
            directory=out/artifact['id']
            same(artifact_files(directory),artifact['files'],'retained file inventory changed')
            for name,key in [('generated.vive','core'),('generated.rs','rust'),('observer.rs','observer')]:
                same(norm(read_exact(directory/name)),artifact[key],'retained artifact changed')
            same(normalized(decode(read_exact(directory/'source-map.json'))),artifact['map'],'map changed')
            same(decode(read_exact(directory/'inputs.json')),artifact['inputs'],'input tape changed')
        same(read_exact(out/'prerequisite-main.json'),main_text,'prerequisite sidecar changed')
        same(read_exact(args.main_report),main_text,'supplied prerequisite receipt changed')
        report['protection_after']=protection()
        same(report['protection_after'],report['protection'],'protected sources changed at final boundary')
        report['artifacts_verified']=True
        cleanup()
        require(not report.get('cleanup_errors') and not report['remaining_outputs'],'cleanup is incomplete')
        unchanged()
        report['initializers_after']=initializers()
        report['coverage']=dict(e.COUNTS)
        report['status']=e.PASSED
        report['validated']=e.validate_report(normalized(report),frozen,main_receipt)
        save()
        result=0
    except BaseException as error:
        report.update(status='failed',error=type(error).__name__+': '+str(error))
        try:
            save()
        except BaseException as journal_error:
            report['journal_error']=str(journal_error)
        if isinstance(error,(KeyboardInterrupt,SystemExit)):
            interrupted=error
    finally:
        try:
            cleanup()
        except BaseException as cleanup_error:
            result=1
            report.update(status='failed',error='cleanup: '+type(cleanup_error).__name__+': '+str(cleanup_error))
        try:
            validator=(lambda data:e.validate_report(data,frozen,main_receipt)) if result==0 else journal_api.validate_failed_report
            journal.finalize(report,validator)
        except BaseException as error:
            result=1
            report.update(status='failed',journal_error=type(error).__name__+': '+str(error))
            try:
                journal_api.write_report_exclusive(out/'report.json',normalized(report),journal_api.validate_failed_report)
            except BaseException:
                pass
        try:
            journal.progress(report,force=True)
        except BaseException:
            pass
        journal.close()
    if interrupted is not None:
        raise interrupted
    if result:
        print(report.get('error',report.get('journal_error','main replay failed')),file=sys.stderr)
        return 1
    print('PASS: controlled13 in six arms plus common Count; 158 Reference/316 native; 316 Rust outputs retired. No cost verdict.')
    return 0


if __name__=='__main__':
    raise SystemExit(main())
