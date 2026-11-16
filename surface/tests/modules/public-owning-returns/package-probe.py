"""Prepare four existing-package carrier-return probes; opt in with --execute.

Only package source admission is observed. A recorded exit0/1 is a capability
observation, not runtime, ownership-cleanup or native qualification.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PREPARE = ROOT/'surface/authoring/public-owning-contracts/package-probe.py'


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--package-core', type=Path,
        default=Path(os.environ.get('VIVE_PACKAGE_CORE', ROOT/'core/.lake/build/bin/packageCore')))
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args()
    require(args.output.is_absolute(), '--output must be an absolute fresh /tmp directory')
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')), 'fixtures/cache must remain under /tmp')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='preparing', commands=[], observations=[])
    code = 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        spec = importlib.util.spec_from_file_location('owning_return_probe_sources', HERE/'sources.py')
        sources = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(sources)
        # The prepare-only mode needs no compiler. Execute requires an existing
        # binary and passes it explicitly, preventing a packageCore auto-build.
        require(args.package_core.is_absolute(), 'absolute prebuilt packageCore path required')
        tools = [ROOT/'vive', PREPARE, Path(__file__).resolve(), HERE/'sources.py',
                 sources.RECIPE, sources.contracts.BASE]
        if args.execute:
            require(args.package_core.is_file() and os.access(args.package_core, os.X_OK),
                    'prebuilt executable packageCore required')
            tools.append(args.package_core)
        identities = {str(path): (path.stat().st_size, path.stat().st_mtime_ns)
                      for path in tools}

        def guard():
            require(git('rev-parse', 'HEAD') == revision, 'HEAD changed')
            for path, identity in identities.items():
                info = Path(path).stat()
                require((info.st_size, info.st_mtime_ns) == identity, 'tool/input changed: '+path)

        def run(label, argv, *, env=None):
            guard()
            command = list(map(str, argv))
            try:
                result = subprocess.run(command, cwd=ROOT, env=env,
                                        capture_output=True, text=True, timeout=600)
                record = dict(id=label, argv=command, exit=result.returncode,
                              stdout=result.stdout, stderr=result.stderr)
            except subprocess.TimeoutExpired as error:
                def decoded(value):
                    return value.decode(errors='replace') if isinstance(value, bytes) else value or ''
                record = dict(id=label, argv=command, exit=None, status='timeout',
                              stdout=decoded(error.stdout), stderr=decoded(error.stderr))
                report['commands'].append(record)
                (out/(label+'.json')).write_text(json.dumps(record, indent=2)+'\n')
                save()
                raise
            report['commands'].append(record)
            (out/(label+'.json')).write_text(json.dumps(record, indent=2)+'\n')
            save()
            guard()
            return result

        scaffold = out/'scaffold'
        prepared = run('prepare-existing-package-recipe', [sys.executable, PREPARE,
            '--output', scaffold, '--revision', revision, '--package-core', args.package_core])
        require(prepared.returncode == 0, 'existing prepare-only recipe failed')
        require(json.loads((scaffold/'report.json').read_text())['status'] == 'prepared',
                'existing scaffold did not report prepared')
        inputs = out/'inputs'
        inputs.mkdir()
        external, cache = scaffold/'external-client', scaffold/'cache'
        argv = list(map(str, [ROOT/'vive', 'package', 'check', external, '--cache', cache]))
        cases = []
        for kind in sources.ACCEPTED:
            path = inputs/(kind+'.vive')
            path.write_text(sources.client_source(kind))
            cases.append(dict(id=kind, source=str(path), sha256=digest(path), argv=argv,
                desired_exit=0, permitted_probe_exits=[0,1], current_package_observation='unrun',
                standalone_baseline=dict(code=sources.CURRENT_REFUSAL[0],
                                         message=sources.CURRENT_REFUSAL[1])))
        plan = dict(revision=revision, package_core=str(args.package_core),
            scope='Existing package source admission of four frozen explicit direct-return candidates only.',
            preparation='Existing package-probe.py default prepare-only subcommand; no package command.',
            cases=cases, caveats=[
                'Standalone first refusals do not predict package admission: package preparation may use a different frontend path.',
                'Exit0 records package check acceptance only; exit1 records its exact refusal/failure without inferring a semantic diagnostic.',
                'Any other exit, timeout, HEAD change or tool change stops the receiver; original stdout/stderr/status are retained.',
                'The same scaffold client path and dependency cache are reused across the four exact frozen texts.',
                'Prospective transfer/Code64/consumed-refusal contexts remain independent and unexecuted here.',
                'No package run, native owning export, compiler build, new profile, runtime or refinement guarantee is attempted.',
            ])
        # Freeze each desired/current observation and exact input before the
        # first capability command. Preparation issued no package command.
        (out/'plan.json').write_text(json.dumps(plan, indent=2)+'\n')
        report.update(status='prepared', revision=revision, scope=plan['scope'],
            caveats=plan['caveats'], tools=identities,
            source_hashes={case['id']:case['sha256'] for case in cases})
        save()
        if args.execute:
            report['status'] = 'running'
            env = dict(os.environ, VIVE_PACKAGE_CORE=str(args.package_core))
            for case in cases:
                guard()
                source = Path(case['source'])
                require(digest(source) == case['sha256'], 'frozen candidate changed: '+case['id'])
                (external/'client.vive').write_bytes(source.read_bytes())
                result = run(case['id'], case['argv'], env=env)
                require(result.returncode in case['permitted_probe_exits'],
                        case['id']+': unexpected probe exit '+str(result.returncode))
                report['observations'].append(dict(id=case['id'], exit=result.returncode,
                    status='package-check-accepted' if result.returncode == 0 else 'recorded-refusal-or-failure'))
                save()
            report['status'] = 'recorded-capabilities'
        guard()
        code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    save()
    (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','failure','observations')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
