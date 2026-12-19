"""Bounded readonly source/package/cache and real bodyless-worker admission gate.

Uses the existing package driver; no compiler build or new packager. Native
objects are packaged but no new native runtime or end-to-end proof is claimed.
"""
import argparse
from contextlib import closing
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT/'core'
sys.path.insert(0, str(ROOT))
from core.tools.packages import distribution
from core.tools.packages.cache import namespace, snapshot

KEEP = 'pub proc keep in x:word ok = err =\n  eq x x ?\n  return ok\nend\n'
DEPENDENCY = KEEP+'''pub proc touch_ok in x:word ok = err =
  add x x 1
  return ok
end
pub proc touch_err in x:word ok = err =
  add x x 1
  return err
end
'''
WRAPPER = '''pub proc probe in val seed:word result?:word ok = result err =
  locals x:word
  set x seed
  call relay x -> accepted refused
accepted:
  move x result
  return ok
refused:
  move x result
  return ok
end
'''


def require(value, message):
    if not value:
        raise ValueError(message)


def once(text, before, after):
    require(text.count(before) == 1, 'mutation must replace exactly one occurrence')
    return text.replace(before, after, 1)


def client(target='keep', mode='ordinary'):
    if mode == 'Core':
        helper = f'proc relay in x:word ok = err =\n  call {target} x ?\n  return ok\nend\n'
    else:
        helper = f'fn relay({"edit " if mode == "edit" else ""}x:word)\n  invoke {target}(x) ?\n'
    return f'import readonly_dep ({target})\n'+helper+'\n'+WRAPPER


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--tools-source', required=True)
    parser.add_argument('--package-core', type=Path, required=True)
    parser.add_argument('--cc', default='/usr/bin/cc')
    args = parser.parse_args()
    require(args.output.is_absolute(), 'absolute fresh output required')
    out = args.output.resolve()
    require(out != Path('/tmp') and out.is_relative_to(Path('/tmp')), 'fresh /tmp child required')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='preparing', commands=[], observations=[], retired=[])
    code = 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT)

    try:
        require(all(re.fullmatch('[0-9a-f]{40}', value) for value in (args.revision,args.tools_source)),
                'full lowercase revision and tools-source commits required')
        require(git('rev-parse','HEAD').decode().strip() == args.revision, 'HEAD differs')
        require(git('cat-file','-t',args.tools_source).strip() == b'commit', 'available tools-source commit required')
        require(args.package_core.is_absolute() and args.package_core.is_file() and os.access(args.package_core,os.X_OK), 'absolute prebuilt packageCore required')
        cc = shutil.which(args.cc); require(cc, 'system C compiler required')
        inputs = [Path(__file__).resolve(),ROOT/'vive',*sorted((CORE/'tools/packages').glob('*.py')),
                  CORE/'Vive/Core/ScalarInputs.lean',CORE/'Vive/Core/Check.lean',
                  CORE/'Vive/Source/Signature.lean',CORE/'Vive/Surface/Frame/Logical.lean',
                  CORE/'Vive/Compiler/Package/Image.lean',CORE/'Vive/Compiler/Package/Admission.lean',
                  CORE/'Vive/Core/IR/Declarations.lean',CORE/'Vive/Frontend.lean',
                  CORE/'Vive/Frontend/Layouts.lean',CORE/'Vive/Core/ExclusiveSlices.lean']
        blobs = {}
        for path in inputs:
            rel = path.relative_to(ROOT).as_posix()
            require(path.read_bytes() == git('show',args.revision+':'+rel), 'input differs from Git: '+rel)
            blobs[rel] = git('rev-parse',args.revision+':'+rel).decode().strip()
        guarded = [*inputs,args.package_core,Path(cc)]
        identities = {path:(path.stat().st_size,path.stat().st_mtime_ns) for path in guarded}
        env = dict(os.environ,VIVE_PACKAGE_CORE=str(args.package_core),CC=cc)
        dep, consumer, cache = out/'dep',out/'consumer',out/'cache'
        dep.mkdir(); consumer.mkdir()
        (dep/'vive.toml').write_text('[package]\nlanguage="1"\nname="readonly_dep"\nversion="1"\n')
        manifest = '[package]\nlanguage="1"\nname="readonly_consumer"\nversion="1"\n[dependencies]\nreadonly_dep={DEPENDENCY}\n'
        source_manifest = manifest.replace('DEPENDENCY','path="../dep"')
        binary_manifest = manifest.replace('DEPENDENCY','artifact="../dep.vpkg"')
        dep_file, client_file = dep/'lib.vive',consumer/'lib.vive'
        dep_file.write_text(DEPENDENCY); client_file.write_text(client())
        (consumer/'vive.toml').write_text(source_manifest)
        changed_ok = once(DEPENDENCY,'  eq x x ?\n','  add x x 1\n')
        changed_err = once(changed_ok,KEEP.replace('  eq x x ?\n','  add x x 1\n'),
                           KEEP.replace('  eq x x ?\n','  add x x 1\n').replace('return ok','return err'))
        require([s for s in DEPENDENCY.splitlines() if s.startswith('pub proc ')] ==
                [s for s in changed_ok.splitlines() if s.startswith('pub proc ')] ==
                [s for s in changed_err.splitlines() if s.startswith('pub proc ')], 'mutation changes authored signature')
        versions = dict(keep=client(),touch_ok=client('touch_ok'),touch_err=client('touch_err'),
                        edit=client('touch_err','edit'),Core=client('touch_err','Core'))
        package = lambda action,where=consumer,*flags: list(map(str,[ROOT/'vive','package',action,where,'--cache',cache,*flags]))
        archive = out/'dep.vpkg'
        unit, unit_paths, old_unit, old_paths = [out/name for name in ('unit.json','unit-paths.json','old-unit.json','old-unit-paths.json')]
        old_source, old_source_paths = out/'old-source.json',out/'old-source-paths.json'
        phases = [
            ('cold','check','keep',0,None),('warm','check','keep',0,None),
            ('source-observe','run','keep',0,10),('source-touch-ok','check','touch_ok',1,'requires edit'),
            ('source-touch-err','check','touch_err',1,'requires edit'),('source-edit','check','edit',0,None),
            ('Core-writeback','run','Core',0,11),('before-mutation','check','keep',0,None),
            ('same-signature-OK-write','check','keep',1,'requires edit'),
            ('same-signature-ERR-write','check','keep',1,'requires edit'),
            ('restored','check','keep',0,None),('pack-provider','pack','keep',0,None),
            ('bodyless-keep','check','keep',0,None),('bodyless-touch-ok','check','touch_ok',1,'requires edit'),
            ('bodyless-touch-err','check','touch_err',1,'requires edit'),('bodyless-edit','check','edit',0,None),
            ('old-member-archive','check','keep',1,'package lacks logical readonly admission metadata'),
            ('old-client-archive','check','keep',1,'package lacks logical readonly admission metadata'),
            ('valid-Lean-reader','declarations','keep',0,None),
            ('old-Core-Lean-reader','declarations','keep',1,'requiredReadOnly'),
            ('old-Source-Lean-reader','declarations','keep',1,'Source.Signature.entry')]
        commands = {}
        for label,action,_version,_exit,_expected in phases:
            if action == 'pack':
                argv = package('pack',dep,'--profile','dev','--cc',cc,'--emit-dir',out/'provider-c','-o',archive)
            elif action == 'declarations':
                request = {'valid-Lean-reader':unit_paths,'old-Core-Lean-reader':old_paths,
                           'old-Source-Lean-reader':old_source_paths}[label]
                argv = list(map(str,[args.package_core,'declarations',request,out/(label+'.output.json')]))
            else:
                argv = package(action)
                if action == 'run': argv += ['--entry','probe','--inputs','10']
            commands[label] = argv
        plan = dict(revision=args.revision,tools_source_declared=args.tools_source,
            scope='Two-package readonly admission/cache/bodyless permission gate; package Reference observes two literal scalar outputs. No fresh native runtime, theorem, ABI, performance or task-cost claim.',
            dependency_sources=dict(original=DEPENDENCY,OK_write=changed_ok,ERR_write=changed_err),
            consumer_sources=versions,manifests=dict(source=source_manifest,bodyless=binary_manifest),
            phases=[dict(id=l,action=a,client=v,expected_exit=e,expected=d,argv=commands[l]) for l,a,v,e,d in phases],
            expected_commands=21,expected_refusals=10,
            cleanup='Own fresh cache and three object-containing archives retire only after all consumers pass; preserve entire outputs on unexpected failure/timeout.',
            limits='CLI subprocess argv/statuses are captured; package driver internal C commands remain its own implementation. Existing compiler source declaration and selected input/tool guards are not full SDK provenance.')
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(status='running',revision=args.revision,tools_source_declared=args.tools_source,
                      input_blobs=blobs,scope=plan['scope'],tools={str(p):digest(p) for p in (args.package_core,Path(cc))})
        save()

        active_dependency,active_client,active_manifest = DEPENDENCY,versions['keep'],source_manifest
        captured_inputs = {dep/'vive.toml':digest(dep/'vive.toml')}

        def guard():
            require(git('rev-parse','HEAD').decode().strip() == args.revision, 'HEAD changed')
            require(all((p.stat().st_size,p.stat().st_mtime_ns)==v for p,v in identities.items()), 'selected tool/input changed')
            require(dep_file.read_text()==active_dependency and client_file.read_text()==active_client and
                    (consumer/'vive.toml').read_text()==active_manifest, 'generated fixture changed')
            require(all(digest(path)==value for path,value in captured_inputs.items()), 'captured image changed')

        def run(label,expected_exit):
            guard(); started=time.monotonic()
            try:
                result=subprocess.run(commands[label],cwd=ROOT,env=env,capture_output=True,text=True,timeout=60)
                receipt=dict(id=label,argv=commands[label],expected_exit=expected_exit,exit=result.returncode,
                             stdout=result.stdout,stderr=result.stderr,seconds=time.monotonic()-started,
                             fixture_inputs={str(p):p.read_text() for p in (dep_file,client_file,consumer/'vive.toml')})
            except subprocess.TimeoutExpired as error:
                decode=lambda v:v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                receipt=dict(id=label,argv=commands[label],expected_exit=expected_exit,exit=None,status='timeout',
                             stdout=decode(error.stdout),stderr=decode(error.stderr),seconds=time.monotonic()-started)
                report['commands'].append(receipt); report['child_timeout']=True; save(); raise
            report['commands'].append(receipt);save();guard()
            require(result.returncode==expected_exit,label+': unexpected exit '+str(result.returncode))
            return result

        def cache_snapshot(label):
            with closing(snapshot(namespace(cache,consumer/'vive.toml',args.package_core))) as db:
                rows=db.execute("SELECT kind,key,value FROM artifacts WHERE kind IN ('header','body','admission') ORDER BY kind,key").fetchall()
            captured=[dict(kind=k,key=key,value=json.loads(value)) for k,key,value in rows]
            (out/(label+'-cache.json')).write_text(json.dumps(captured,indent=2)+'\n')
            return captured

        def mutate_archive(path,image):
            with ZipFile(archive) as original,ZipFile(path,'w') as target:
                for entry in original.infolist():
                    target.writestr(entry,json.dumps(image).encode() if entry.filename=='interface.json' else original.read(entry.filename))

        for label,action,version,expected_exit,expected in phases:
            guard()
            active_client=versions[version]
            if client_file.read_text()!=active_client: client_file.write_text(active_client)
            if label=='same-signature-OK-write': active_dependency=changed_ok;dep_file.write_text(active_dependency)
            elif label=='same-signature-ERR-write': active_dependency=changed_err;dep_file.write_text(active_dependency)
            elif label=='restored': active_dependency=DEPENDENCY;dep_file.write_text(active_dependency)
            if label=='bodyless-keep': active_manifest=binary_manifest;(consumer/'vive.toml').write_text(active_manifest)
            elif label.startswith('old-') and label.endswith('-archive'):
                old_archive=out/(label+'.vpkg')
                active_manifest=binary_manifest.replace('../dep.vpkg','../'+old_archive.name)
                (consumer/'vive.toml').write_text(active_manifest)
            result=run(label,expected_exit)
            if expected_exit:
                require(expected in result.stdout+result.stderr,label+': unrelated refusal')
            elif action=='run':
                require(json.loads(result.stdout)==dict(status='ok',result=expected),label+': exact writeback differs')
            if label=='warm':
                stats=json.loads(result.stdout)
                require(not stats['checked'] and not stats['admitted_packages'],'unchanged consumer did not use warm admission')
                captured=cache_snapshot(label)
                headers=[r['value'] for r in captured if r['kind']=='header']
                members=[m for h in headers for m in h['members']]
                relay=[m for m in members if m['signature']['isPrivate'] and m['signature']['requiredReadOnly']==[0]]
                require(len(relay)==1 and relay[0]['signature']['name']!='relay','private caller obligation/name binding differs')
                frames=[d['procedure']['frame'] for h in headers for module in h['headers'] for d in module['declarations']
                        if d.get('procedure') and d['procedure']['name']=='relay']
                require(len(frames)==1 and [f['slot']['formal']['mode'] for f in frames[0]['entry']]==['read'],
                        'Source slot request did not survive package capture')
                bodies=[r['value'] for r in captured if r['kind']=='body' and r['value']['decl']['name']==relay[0]['signature']['name']]
                require(len(bodies)==1 and bodies[0]['decl']['requiredReadOnly']==[0],'checked body lost request')
            if label=='pack-provider':
                metadata,image=distribution.read(archive)
                (out/'archive-interface.json').write_text(json.dumps(image,indent=2)+'\n')
                (out/'archive-package.json').write_text(json.dumps(metadata,indent=2)+'\n')
                with ZipFile(archive) as zipped:
                    require(all(v['path'] in zipped.namelist() for v in metadata['objects'].values()),'native archive objects missing')
                    require(all('bodies/'+str(i)+'.json' not in zipped.namelist() for i in range(len(image['members']))),'provider body unexpectedly published')
                require(metadata['objects'] and len(image['members'])==3 and all(m['body'] is None for m in image['members']),'actual bodyless compiled provider required')
                workers = {m['signature']['name']: m['abi']['readOnly'] for m in image['members']}
                export = image['logical']['readonly_dep@1/']['core']
                permissions = {name: workers[target] for name, target in export.items()}
                require(permissions==dict(keep=[0],touch_ok=[],touch_err=[]),'producer permissions differ')
                unit.write_text(json.dumps(image));unit_paths.write_text(json.dumps([str(unit)]))
                missing=copy.deepcopy(image);del missing['members'][0]['signature']['requiredReadOnly']
                old_unit.write_text(json.dumps(missing));old_paths.write_text(json.dumps([str(old_unit)]))
                mutate_archive(out/'old-member-archive.vpkg',missing)
                selected=copy.deepcopy(image);signature=copy.deepcopy(selected['members'][0]['signature'])
                del signature['requiredReadOnly'];selected['clientSignatures']={selected['members'][0]['signature']['name']:signature}
                (out/'old-client-interface.json').write_text(json.dumps(selected,indent=2)+'\n')
                mutate_archive(out/'old-client-archive.vpkg',selected)
                missing_source=copy.deepcopy(image)
                frames=[d['procedure']['frame'] for module in missing_source['headers'] for d in module['declarations'] if d.get('procedure')]
                del frames[0]['entry'][0]['slot']['formal']['mode']
                old_source.write_text(json.dumps(missing_source));old_source_paths.write_text(json.dumps([str(old_source)]))
                captured_inputs.update({path:digest(path) for path in [archive,out/'old-member-archive.vpkg',out/'old-client-archive.vpkg',
                    unit,unit_paths,old_unit,old_paths,old_source,old_source_paths]})
                report['captured_inputs']={str(path):value for path,value in captured_inputs.items()};save()
            if action=='declarations' and expected_exit:
                require(not (out/(label+'.output.json')).exists(),label+': refused reader published output')
            report['observations'].append(dict(id=label,exit=result.returncode));save()
        require(len(report['commands'])==21 and sum(r['exit']==1 for r in report['commands'])==10,'gate counts differ')
        cache_snapshot('final');guard()
        for path in [cache,archive,out/'old-member-archive.vpkg',out/'old-client-archive.vpkg']:
            require(path.parent==out and not path.is_symlink(),'cleanup path ownership differs')
            files=list(path.rglob('*')) if path.is_dir() else [path]
            info=dict(path=str(path),bytes=sum(p.stat().st_size for p in files if p.is_file()),
                      allocated=sum(p.stat().st_blocks*512 for p in files if p.is_file()))
            if path.is_dir(): shutil.rmtree(path)
            else: path.unlink()
            report['retired'].append(info)
        report.update(status='passed',counts=dict(commands=21,refusals=10,package_Reference=2));code=0
    except Exception as error:
        report.update(status='failed',failure=str(error),retention='Preserve owned outputs for first-failure diagnosis; no cleanup while consumers may remain.')
    save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','failure','counts')}))
    return code


if __name__=='__main__':
    raise SystemExit(main())
