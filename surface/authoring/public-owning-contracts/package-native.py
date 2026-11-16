"""External owning-package native dev/release with one retained actor instance."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PRIOR = ROOT/'surface/tests/resources/buffered-writer/uncertainty'


def require(value, message):
    if not value:
        raise ValueError(message)


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--package-core', type=Path, default=ROOT/'core/.lake/build/bin/packageCore')
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    require(args.output.is_absolute(), '--output must be an absolute fresh directory')
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')), 'fixtures and native cache belong under /tmp')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], grants=[], native=[], cleanup=[], retired=[])
    owned, cache, code = [], None, 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        revision = git('rev-parse','HEAD')
        require(revision == git('rev-parse',args.revision), 'HEAD differs')
        require(args.package_core.is_absolute() and args.package_core.is_file(), 'prebuilt absolute packageCore required')
        cc = shutil.which(args.cc)
        require(cc, 'system C compiler required')
        tools = {'packageCore':args.package_core, 'cc':Path(cc)}
        stats = {name:(path.stat().st_size,path.stat().st_mtime_ns) for name,path in tools.items()}
        env = dict(os.environ,VIVE_PACKAGE_CORE=str(args.package_core))
        observer = module('package_native_writer_observer',PRIOR/'check.py')
        cases = json.loads((PRIOR/'CASES.json').read_text())['rows']
        wires = json.loads((PRIOR/'WIRE.json').read_text())['rows']
        controls = json.loads((PRIOR/'CLEANUP-CONTROLS.json').read_text())['rows']
        require(len(cases) == 6 and len(controls) == 3, 'cohort changed')
        for name,pin in (('CASES.json','ad72cdb1a'),('WIRE.json','ad72cdb1a'),
                         ('CLEANUP-CONTROLS.json','58f0c8d1d')):
            path = PRIOR/name
            require(path.read_bytes() == subprocess.check_output(['git','show',
                pin+':'+str(path.relative_to(ROOT))],cwd=ROOT), 'frozen cohort changed: '+name)

        def guard():
            require(git('rev-parse','HEAD') == revision, 'HEAD changed')
            require(all((path.stat().st_size,path.stat().st_mtime_ns) == stats[name]
                        for name,path in tools.items()), 'tool changed')

        def run(label,argv,expected=0):
            guard()
            command = list(map(str,argv))
            try:
                result = subprocess.run(command,cwd=ROOT,env=env,capture_output=True,
                                        text=True,timeout=600)
            except subprocess.TimeoutExpired:
                report['child_timeout'] = True
                save()
                raise
            report['commands'].append(dict(label=label,argv=command,expected=expected,
                exit=result.returncode,stdout=result.stdout,stderr=result.stderr))
            save()
            require(result.returncode == expected,label+': unexpected exit '+str(result.returncode))
            guard()
            return result

        scaffold = out/'scaffold'
        run('prepare-existing-package-recipe',[sys.executable,HERE/'package-probe.py',
            '--output',scaffold,'--revision',revision,'--package-core',args.package_core])
        external, cache = scaffold/'external-client', scaffold/'cache'
        manifest = external/'vive.toml'
        original = manifest.read_text()
        ungranted = original+'\n[exports]\n"client.run"="vive_writer_run"\n'
        granted = ungranted+'\n[native]\ntrust=["writer_raw@1/provider.vive"]\n'
        (out/'manifest-ungranted.toml').write_text(ungranted)
        (out/'manifest-granted.toml').write_text(granted)
        profiles = [('dev','0'),('release','3')]
        commands = []
        for profile,opt in profiles:
            work = out/profile
            work.mkdir()
            actor, archive, binary = work/'actor.o',work/'libwriter.a',work/'native'
            owned.extend([('object',actor),('archive',archive),('executable',binary)])
            actor_cc = [cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-fPIC','-O'+opt,
                        '-I',PRIOR,'-c',PRIOR/'writer_actor.c','-o',actor]
            build = [ROOT/'vive','package','build',external,'--cache',cache,
                '--profile',profile,'--kind','static','--cc',cc,
                '--cflag=-include','--cflag='+str(PRIOR/'writer_actor.h'),
                '--provider-object',actor,'--output',archive]
            host_cc = [cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-O'+opt,
                       '-I',PRIOR,PRIOR/'host.c',archive,'-o',binary]
            commands.append(dict(profile=profile,opt=opt,actor_cc=list(map(str,actor_cc)),
                package_build=list(map(str,build)),host_cc=list(map(str,host_cc)),
                missing_grant_expected_exit=1,
                missing_grant_diagnostic='requires host trust for declaring module',
                grant='writer_raw@1/provider.vive',
                runs=[dict(id=row['id'],argv=list(map(str,[binary,i,*map(int,row['inputs'])])))
                      for i,row in enumerate(cases+controls)]))
        plan = dict(revision=revision,profiles=commands,
            topology='actor.o appears once inside the static package archive via --provider-object; host.c links that archive without actor.o again. Worker C gets the existing actor prototypes through -include.',
            scope='Original six native histories and three separate cleanup controls, informed reuse at package dev/O0 and release/O3. Existing synchronous file actor; no new independent histories, native theorem, deployment gain or complete task cost.',
            original_cases=cases,wire=wires,cleanup_controls=controls)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(revision=revision,scope=plan['scope'],topology=plan['topology'],
            build='Prebuilt packageCore; native C/archive compilation only; HEAD and selected tool size/mtime guards, not full compiler provenance.')
        for profile in commands:
            name = profile['profile']
            manifest.write_text(ungranted)
            run(name+'-actor-cc',profile['actor_cc'])
            refused = run(name+'-missing-grant',profile['package_build'],expected=1)
            require('requires host trust for declaring module' in refused.stderr and
                'writer_raw@1/provider.vive' in refused.stderr,'unrelated missing-grant refusal')
            report['grants'].append(dict(profile=name,exit=1,declaring_module='writer_raw@1/provider.vive'))
            manifest.write_text(granted)
            built = run(name+'-package-build',profile['package_build'])
            report.setdefault('builds',[]).append(dict(profile=name,observed=json.loads(built.stdout)))
            run(name+'-host-cc',profile['host_cc'])
            for i,row in enumerate(cases+controls):
                observed = json.loads(run(name+'-'+row['id'],profile['runs'][i]['argv']).stdout)
                report['native' if i < 6 else 'cleanup'].append(dict(profile=name,opt=profile['opt'],
                    id=row['id'],observed=observed))
                save()
                if i < 6:
                    observer.compare_native(observed,row,wires[i])
                else:
                    actor = observed['actor']
                    require((observed['ok'],observed['words'],observed['raw_words']) ==
                        (False,[],[987654321]),'cleanup publication differs')
                    require((actor['sink'],actor['final_live'],actor['phase'],actor['terminal_count'],
                        actor['counts']['close_attempts'],actor['counts']['closes']) ==
                        ([],False,'Dead',1,1,1),'cleanup physical settlement differs')
                    for key in ('flush_outcome_calls','dirty_discard_calls','unknown_release_calls'):
                        require(actor['counts'][key] == row['expected'][key],row['id']+': '+key)
        require((len(report['native']),len(report['cleanup']),len(report['grants'])) == (12,6,2),
                'incomplete package native matrix')
        report.update(status='passed',counts=dict(native=12,cleanup=6,grants=2),
            command_exits={str(value):sum(row['exit'] == value for row in report['commands'])
                           for value in {row['exit'] for row in report['commands']}})
        code = 0
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout'):
            report['retained_after_timeout'] = [str(path) for _,path in owned if path.exists()]
        else:
            for kind,path in owned:
                if path.is_file():
                    info = path.stat()
                    report['retired'].append(dict(kind=kind,path=str(path),bytes=info.st_size,
                        allocated=info.st_blocks*512,sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
                    path.unlink()
        if code == 0 and cache and cache.is_dir():
            files = [path for path in cache.rglob('*') if path.is_file()]
            report['retired_cache'] = dict(path=str(cache),files=len(files),
                bytes=sum(path.stat().st_size for path in files),
                allocated=sum(path.stat().st_blocks*512 for path in files))
            shutil.rmtree(cache)
        elif cache and cache.exists():
            report['retained_failure_cache'] = str(cache)
        save()
        (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','failure','counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
