"""Freeze a mixed-package capability probe; execute only with --execute.

Uses existing package syntax and a prebuilt packageCore. Writer admission may
refuse before authority is reachable; that first diagnostic is evidence, not a
reason to relax admission. No runtime, payload-refinement or token claim follows.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PACKET = ROOT/'surface/tests/modules/public-owning-contracts'
PROVIDER = ROOT/'surface/tests/resources/buffered-writer/uncertainty/provider.vive'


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
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args()
    require(args.output.is_absolute(), '--output must be an absolute fresh directory')
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')), 'probe fixtures and dependency cache belong under /tmp')
    out.mkdir(parents=True, exist_ok=False)
    cache = out/'cache'
    report = dict(status='preparing', commands=[], observations=[])
    code = 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    def package(directory, name, files, *, interface=None, core=(), surface=(), dependencies=()):
        path = out/directory
        path.mkdir()
        for filename, text in files.items():
            (path/filename).write_text(text)
        manifest = '[package]\nname='+json.dumps(name)+'\nversion="1"\n'
        if interface or surface:
            manifest += 'sources=[]\n[[module]]\nname='+json.dumps('shared' if interface else 'writer_contract' if directory.startswith('writer') else 'client')+'\n'
            if interface:
                manifest += 'interface='+json.dumps(interface)+'\n'
            manifest += 'core='+json.dumps(list(core))+'\nsurface='+json.dumps(list(surface))+'\n'
        else:
            manifest += 'sources='+json.dumps(list(core))+'\n'
        if dependencies:
            manifest += '[dependencies]\n'
            for dependency, target in dependencies:
                manifest += dependency+'={path='+json.dumps('../'+target)+',version="1"}\n'
        (path/'vive.toml').write_text(manifest)
        return path

    try:
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        packet = module('public_contract_recipe', PACKET/'sources.py')
        authority = module('public_factory_recipe', PACKET/'authority.py')
        positive = package('positive', 'package_probe_positive', {
            'api.vive': 'module shared; pub domain Byte=0..255; '
                'pub identity(x:Byte)->Byte; pub use(x:Byte)->Byte;\n',
            'core.vive': 'implements identity in x out?\n  set out x\n  return ok\nend\n',
            'surface.vive': 'module shared; implements use(x) { return identity(x); }\n',
        }, interface='api.vive', core=['core.vive'], surface=['surface.vive'])
        raw = package('raw', 'writer_raw', {'provider.vive': PROVIDER.read_text()+authority.FACTORY},
                      core=['provider.vive'])
        contract = packet.CONTRACT+'\npub make_state()->WriteState = make_state;\n'
        writer = package('writer', 'writer_probe', {'contract.vive': contract},
                         surface=['contract.vive'], dependencies=[('writer_raw','raw')])
        # Informed reuse of the full retained policy, byte-for-byte unchanged.
        # Unlike the rebinding neighbors, this client only invokes imported
        # operations; it declares no replacement provider or carrier metadata.
        external = package('external-client', 'external_client',
            {'client.vive': packet.client_source()}, surface=['client.vive'],
            dependencies=[('writer_probe','writer')])
        changed = packet.replace_once(contract, 'pub resource Dirty using drop_dirty;', 'pub resource Dirty;')
        missing = package('writer-missing-finalizer', 'writer_probe', {'contract.vive': changed},
                          surface=['contract.vive'], dependencies=[('writer_raw','raw')])
        changed = packet.replace_once(contract,
            'drop_dirty(take owner:Dirty)->Result[DoneValue,Code] = discard_dirty;\n', '')
        absent = package('writer-absent-finalizer', 'writer_probe', {'contract.vive': changed},
                         surface=['contract.vive'], dependencies=[('writer_raw','raw')])
        prefix = 'module client; import writer_contract as w; pub run(x:Bool)->Bool{return x;}\n'
        factory = package('factory-importer', 'factory_importer', {'client.vive': prefix+
            'forge()->w.WriteState = make_state;\n'}, surface=['client.vive'],
            dependencies=[('writer_probe','writer')])
        consuming = package('consuming-importer', 'consuming_importer', {'client.vive': prefix+
            'thief(take owner:w.Dirty)->w.WriteState = flush_outcome;\n'},
            surface=['client.vive'], dependencies=[('writer_probe','writer')])
        private = package('private-finalizer-importer', 'private_finalizer_importer', {'client.vive': prefix+
            'steal(take owner:w.Clean)->Result[w.DoneValue,w.Code]{return w.drop_clean(owner);}\n'},
            surface=['client.vive'], dependencies=[('writer_probe','writer')])

        def command(action, path):
            return [str(ROOT/'vive'), 'package', action, str(path), '--cache', str(cache)]

        plan = dict(revision=revision, package_core=str(args.package_core), cache=str(cache),
            scope='Existing mixed shared-signature capability and public writer admission/authority probes only; no runtime, native export, new syntax or adoption.',
            caveats=[
                'Writer baseline may refuse before importer authority is reachable; preserve its first actual diagnostic and skip dependent authority cases.',
                'Package Sources.prepare calls Pipeline directly; standalone Resolve.Contracts and its named-outcome authority checks cannot be assumed to run here.',
                'Provider localVariant guards consumed-input variants; a zero-input owning-result factory is a separately required refusal.',
                'Package ABI.ranges returns no numeric range contracts for an owned nominal carrier. Code0..63 in the logical API does not prove a physical owning payload was guarded. Selected-arm Code64 cleanup/runtime tests remain separate and must not be removed.',
                'Checked package admission/cache invalidation is not an ordinary one-body edit transaction or native correctness proof.',
            ], cases=[
                dict(id='shared-positive', argv=command('check',positive), expected_exit=0),
                dict(id='shared-interface', argv=command('interface',positive), expected_exit=0),
                dict(id='actual-provider-dependency', argv=command('check',raw), expected_exit=0),
                dict(id='writer-first-admission', argv=command('check',writer), desired_exit=0,
                     permitted_probe_exits=[0,1], refusal_meaning='profile not reached; preserve exact diagnostic'),
                dict(id='writer-interface', argv=command('interface',writer), expected_exit=0,
                     requires='writer-first-admission accepted'),
                dict(id='external-source-client', argv=command('check',external), expected_exit=0,
                     requires='writer-first-admission accepted'),
                dict(id='missing-finalizer', argv=command('check',missing), expected_exit=1),
                dict(id='absent-private-finalizer', argv=command('check',absent), expected_exit=1),
                dict(id='foreign-zero-input-factory', argv=command('check',factory), expected_exit=1,
                     desired_diagnostic='S_VISIBILITY', requires='writer-first-admission accepted'),
                dict(id='foreign-consuming-binding', argv=command('check',consuming), expected_exit=1,
                     desired_diagnostic='S_VISIBILITY', requires='writer-first-admission accepted'),
                dict(id='private-finalizer-call', argv=command('check',private), expected_exit=1,
                     requires='writer-first-admission accepted'),
            ])
        # Publish all inputs, desired refusals and permitted baseline outcomes
        # before starting any package command. A fresh output never replaces an
        # earlier failed probe receipt or dependency cache.
        (out/'plan.json').write_text(json.dumps(plan, indent=2)+'\n')
        report.update(revision=revision, status='prepared',
            source_hashes={str(path.relative_to(out)): hashlib.sha256(path.read_bytes()).hexdigest()
                           for path in out.rglob('*.vive')})
        save()
        if not args.execute:
            code = 0
        else:
            require(args.package_core.is_absolute() and args.package_core.is_file(), 'prebuilt absolute packageCore required')
            stat = args.package_core.stat()
            identity = (stat.st_size, stat.st_mtime_ns)
            env = dict(os.environ, VIVE_PACKAGE_CORE=str(args.package_core))
            accepted, violations = False, []
            report['status'] = 'running'
            for case in plan['cases']:
                if case.get('requires') and not accepted:
                    report['observations'].append(dict(id=case['id'], status='not-run-baseline-refused'))
                    continue
                require(git('rev-parse','HEAD') == revision, 'HEAD changed')
                require((args.package_core.stat().st_size,args.package_core.stat().st_mtime_ns) == identity,
                        'package compiler changed')
                result = subprocess.run(case['argv'], cwd=ROOT, env=env,
                    capture_output=True, text=True, timeout=600)
                record = dict(id=case['id'], argv=case['argv'], exit=result.returncode,
                              stdout=result.stdout, stderr=result.stderr)
                report['commands'].append(record)
                save()
                if case['id'] == 'writer-first-admission':
                    (out/'writer-first-admission.json').write_text(json.dumps(record,indent=2)+'\n')
                    require(result.returncode in (0,1), 'unexpected writer probe exit')
                    accepted = result.returncode == 0
                    report['writer_admission'] = 'accepted' if accepted else 'refused-before-authority'
                elif result.returncode != case['expected_exit']:
                    violations.append(dict(id=case['id'], expected=case['expected_exit'], actual=result.returncode))
                elif case.get('desired_diagnostic') and case['desired_diagnostic'] not in result.stderr:
                    report['observations'].append(dict(id=case['id'], status='refused-before-desired-authority-diagnostic',
                                                       desired=case['desired_diagnostic']))
                if not accepted and case['id'] in ('missing-finalizer','absent-private-finalizer'):
                    report['observations'].append(dict(id=case['id'],
                        status='baseline-refused; this result alone does not isolate finalizer checking'))
                if case['id'] == 'shared-interface' and result.returncode == 0:
                    api = json.loads(result.stdout)
                    shared = api['modules']['package_probe_positive@1/shared']
                    require(shared['types']['Byte'] == ['domain',[0,255]], 'shared domain differs')
                    require({f['name'] for f in shared['functions']} == {'identity','use'}, 'shared signatures differ')
            require(git('rev-parse','HEAD') == revision, 'HEAD changed')
            require((args.package_core.stat().st_size,args.package_core.stat().st_mtime_ns) == identity,
                    'package compiler changed')
            report.update(violations=violations, status='violations' if violations else
                          'recorded-writer-refusal' if not accepted else 'recorded-admission-and-refusals')
            code = 1 if violations else 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    save()
    (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','failure','writer_admission','violations')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
