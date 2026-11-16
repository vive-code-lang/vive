"""Six writer uncertainty histories and three separate custody cleanup controls."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT / 'core'
REFERENCE = ROOT / 'surface/tests/host-ordering/HostReference.lean'


def require(value, message):
    if not value:
        raise ValueError(message)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def compare_native(observed, case, wire):
    require((observed['ok'], observed['words'], observed['raw_words']) ==
            (wire['ok'], wire['words'], wire['words']), 'public result differs')
    actor, expected = observed['actor'], case['expected']
    for key in ('events', 'custody_path', 'sink', 'actual_write_requests',
                'actual_write_results', 'released_tracking_bytes'):
        require(actor[key] == expected[key], case['id'] + ': ' + key)
    for key, value in expected['counts'].items():
        require(actor['counts'][key] == value, case['id'] + ': count ' + key)
    for key in ('known_pending_after_selection', 'safe_replay_suffix'):
        if key in expected:
            require(actor[key] == expected[key], case['id'] + ': ' + key)
    require((actor['final_live'], actor['terminal_count'], actor['writer_identity'],
             actor['phase'], actor['queue'], actor['file_observed']) ==
            (False, 1, 'W17', 'Dead', [], True), 'physical settlement differs')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], reference=[], cleanup_reference=[], native=[],
                  cleanup_native=[], faults=[], refusals=[], provider_snapshots=[], retired=[])
    owned, exit_code = [], 1

    def git(*argv):
        return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()

    def save():
        temp = out / 'report.next.json'
        temp.write_text(json.dumps(report, indent=2) + '\n')
        temp.replace(out / 'report.json')

    try:
        require(sys.platform.startswith('linux'), 'Linux file adapter required')
        head = git('rev-parse', 'HEAD')
        require(head == git('rev-parse', args.revision), 'HEAD differs')
        require(args.lake.is_absolute() and args.lake.is_file(), 'absolute Lake required')
        cc = shutil.which(args.cc)
        require(cc, 'C compiler required')
        h = load('uncertainty_guard', ROOT / 'surface/tests/resources/stack-four/check.py')
        model = load('uncertainty_model', HERE / 'model.py')
        for name in ('source.vive', 'CASES.json', 'WIRE.json', 'ACTORS.json', 'CALL-CONTRACT.md'):
            require((HERE/name).read_bytes() == subprocess.check_output(
                ['git', 'show', 'ad72cdb1a:' + str((HERE/name).relative_to(ROOT))], cwd=ROOT), 'frozen input changed: ' + name)
        require((HERE/'CLEANUP-CONTROLS.json').read_bytes() == subprocess.check_output(
            ['git', 'show', '58f0c8d1d:' + str((HERE/'CLEANUP-CONTROLS.json').relative_to(ROOT))], cwd=ROOT), 'cleanup controls changed')
        cases = json.loads((HERE/'CASES.json').read_text())['rows']
        wires = json.loads((HERE/'WIRE.json').read_text())
        controls = json.loads((HERE/'CLEANUP-CONTROLS.json').read_text())['rows']
        require(len(cases) == 6 and len(controls) == 3 and
                [x['id'] for x in cases] == [x['id'] for x in wires['rows']], 'cohort changed')
        _, modules, sdk = h.lean_project_closure(reader=REFERENCE, core=CORE)
        native_dependencies = h.lean_native_dependencies(modules, core=CORE)
        paths = [ROOT/p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if p.endswith('.py')]
        paths += [p for p in HERE.iterdir() if p.is_file() and p.name != 'README.md']
        paths += [REFERENCE, ROOT/'surface/vive', CORE/'lean-toolchain',
                  ROOT/'surface/tests/resources/stack-four/check.py']
        paths += [v['source'] for v in modules.values()] + list((CORE/'runtime').glob('*.h'))
        paths += native_dependencies
        require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core', *paths), 'guarded sources must be clean')
        inputs = {str(p): h.guarded_identity(p) for p in sorted(set(paths))}
        tools = {n: CORE/'.lake/build/bin'/n for n in ('vive', 'nativeC', 'declarations')}
        tools.update(lake=args.lake, lean=args.lake.parent/'lean', cc=Path(cc).absolute(), python=Path(sys.executable).resolve())
        before = {n: dict(path=str(p), **h.guarded_identity(p)) for n, p in tools.items()}
        artifacts = {n: h.guarded_identity(v['artifact']) for n, v in modules.items()}
        report.update(revision=head, packet_revision='ad72cdb1a', cleanup_revision='58f0c8d1d',
            inputs=inputs, tools_before=before, lean_artifacts_before=artifacts,
            lean_imports={n: dict(source=str(v['source']), artifact=str(v['artifact']), imports=v['imports']) for n,v in modules.items()},
            SDK_import_boundaries=sdk, native_runtime_inputs=list(map(str, native_dependencies)), cohort_scope=dict(original_histories=6, post_packet_cleanup_controls=3),
            build_provenance='UNKNOWN prebuilt tool association; no explicit build/repair. Standard CLI declaration refresh is guarded.',
            limits='Scripted Reference observes public scores and elements_held only. Native separately observes actual file data/events and custody. Six histories repeated across modes/O0/O2; three cleanup controls separate. Six replay fault observations reuse Unknown contexts. Minimal default custody witness and two signature neighbors are outside this runtime gate. No SDK/async/durability/OS-generated uncertainty, terminal proof, new resource family or performance claim.')
        env = dict(os.environ, LC_ALL='C', PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH', ''))

        def guard():
            require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
            require(all(h.stat_identity(Path(p)) == v['stat'] for p,v in inputs.items()), 'input changed')
            require(all(h.stat_identity(tools[n]) == v['stat'] for n,v in before.items()), 'tool changed')
            require(all(h.stat_identity(modules[n]['artifact']) == v['stat'] for n,v in artifacts.items()), 'Lean artifact changed')

        def run(label, argv, expected=0):
            guard()
            command = list(map(str, argv))
            result = subprocess.run(command, cwd=CORE, env=env, capture_output=True, text=True, timeout=600)
            report['commands'].append(dict(label=label, argv=command, exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
            save()
            require(result.returncode == expected, label + ': unexpected exit ' + str(result.returncode))
            guard()
            return result.stdout

        def register(path):
            inputs[str(path)] = h.guarded_identity(path)

        def snapshot(provider, label):
            raw = json.loads(run(label, [tools['declarations'], '--snapshot', provider]))
            snap = h.decode(provider, raw)
            for name, _ in snap.sources:
                register(Path(name))
            report['provider_snapshots'].append(dict(label=label, snapshot=raw))
            save()
            return raw

        source, provider = HERE/'source.vive', HERE/'provider.vive'
        options = ['--core-library', provider, '--core-query', 'compiled', '--lake', args.lake]
        run('source-check', [ROOT/'surface/vive', 'check', source, *options])
        api = json.loads(run('source-api', [ROOT/'surface/vive', 'api', source, '--entry', 'run', *options]))
        report['api'] = api
        require(api['functions']['run']['parameters'] == wires['parameters'] and api['functions']['run']['result'] == 'Score', 'public signature differs')
        original_snapshot = snapshot(provider, 'native-provider-snapshot-before')

        def emit(label, dependency, target, mode):
            run(label, [ROOT/'surface/vive', 'emit-core-export', source, '--entry', 'run', '--calls', mode,
                        '--core-library', dependency, '--core-query', 'compiled', '--lake', args.lake, '--output', target])
            register(target)
            run(label+'-Core', [tools['vive'], 'check', target])

        for mode in ('inline', 'shared'):
            work = out/mode
            work.mkdir()
            program, c = work/'program.vive', work/'program.c'
            emit(mode+'-Source', provider, program, mode)
            c.write_text(run(mode+'-export', [tools['nativeC'], 'export', program, 'surface_export', 'vive_writer_run', '--trust-foreign-module', provider]))
            register(c)
            run(mode+'-missing-foreign-grant', [tools['nativeC'], 'export', program, 'surface_export', 'vive_writer_run'], expected=1)
            require('requires host trust for declaring module' in report['commands'][-1]['stderr'], 'missing-grant refusal was unrelated')
            for i, row in enumerate(cases + controls):
                cleanup = i >= 6
                study = work/row['id']
                study.mkdir()
                dependency = study/'provider.vive'
                actions = row['actions'] if not cleanup else cases[2 if i == 8 else 0]['actions']
                dependency.write_text(model.source(actions, core_refusal=i == 7, invalid_payload=i == 8))
                register(dependency)
                snapshot(dependency, mode+'-'+row['id']+'-snapshot')
                target = study/'program.vive'
                emit(mode+'-'+row['id'], dependency, target, mode)
                wire = dict(id=row['id'], inputs=row['inputs'], ok=False, words=[]) if cleanup else wires['rows'][i]
                tape = study/'inputs.json'
                tape.write_text(json.dumps([dict(id=row['id'], procedure='surface_export', inputs=[dict(kind='word', value=int(v)) for v in wire['inputs']])])+'\n')
                register(tape)
                observed = json.loads(run(mode+'-'+row['id']+'-Reference', [args.lake, 'env', 'lean', '--run', REFERENCE, target, tape]))
                require(len(observed) == 1 and (observed[0]['id'], observed[0]['ok'], observed[0]['words'], observed[0]['elements_held']) == (row['id'], wire['ok'], wire['words'], 0), 'Reference differs: '+row['id'])
                report['cleanup_reference' if cleanup else 'reference'].append(dict(mode=mode, id=row['id'], observed=observed[0]))

            def compile_(opt, mutant=False):
                binary = work/('native-O'+opt+('-replay' if mutant else ''))
                owned.append(binary)
                run(mode+'-cc-'+binary.name, [tools['cc'], '-std=c11', '-D_POSIX_C_SOURCE=200809L', '-O'+opt,
                    '-I', CORE/'runtime', '-I', HERE, '-include', HERE/'writer_actor.h', *(['-DRELEASE_REPLAY'] if mutant else []),
                    c, HERE/'writer_actor.c', HERE/'host.c', '-o', binary])
                return binary

            for opt in ('0', '2'):
                binary = compile_(opt)
                for i, row in enumerate(cases + controls):
                    observed = json.loads(run(mode+'-O'+opt+'-'+row['id'], [binary, i, *map(int, row['inputs'])]))
                    report['native' if i < 6 else 'cleanup_native'].append(dict(mode=mode, opt=opt, id=row['id'], observed=observed))
                    save()
                    if i < 6:
                        compare_native(observed, row, wires['rows'][i])
                    else:
                        actor = observed['actor']
                        require((observed['ok'], observed['words'], observed['raw_words']) == (False, [], [987654321]), 'cleanup publication differs')
                        require((actor['sink'], actor['final_live'], actor['phase'], actor['terminal_count'], actor['counts']['close_attempts'], actor['counts']['closes']) == ([], False, 'Dead', 1, 1, 1), 'cleanup physical state differs')
                        for key in ('flush_outcome_calls', 'dirty_discard_calls', 'unknown_release_calls'):
                            require(actor['counts'][key] == row['expected'][key], row['id']+': '+key)
            binary = compile_('2', True)
            for i in (2, 3, 4):
                observed = json.loads(run(mode+'-replay-'+cases[i]['id'], [binary, i, *map(int, wires['rows'][i]['inputs'])]))
                require((observed['ok'], observed['words']) == (True, wires['rows'][i]['words']), 'fault public result differs')
                require(observed['actor']['sink'] != cases[i]['expected']['sink'], 'replay did not change actual file bytes')
                try:
                    compare_native(observed, cases[i], wires['rows'][i])
                except ValueError as detected:
                    report['faults'].append(dict(mode=mode, id=cases[i]['id'], same_public=True, detected=str(detected), observed=observed))
                else:
                    raise ValueError('replay fault escaped observer')
        original = source.read_text()
        for actor in json.loads((HERE/'ACTORS.json').read_text())['refusals']:
            if 'replace' not in actor:
                continue  # Two checked-signature neighbors belong to Source unit coverage.
            require(actor['replace'] in original, 'static selector disappeared')
            path = out/(actor['id']+'.vive')
            path.write_text(original.replace(actor['replace'], actor['with'], 1))
            register(path)
            observed = run(actor['id'], [ROOT/'surface/vive', 'check', path, *options], expected=2)
            report['refusals'].append(dict(id=actor['id'], observed=observed))
        require(snapshot(provider, 'native-provider-snapshot-after') == original_snapshot, 'provider closure changed')
        guard()
        report.update(inputs_after={p:h.identity(Path(p)) for p in inputs}, tools_after={n:h.identity(p) for n,p in tools.items()},
                      lean_artifacts_after={n:h.identity(v['artifact']) for n,v in modules.items()})
        require(all(report['inputs_after'][p]['sha256'] == v['sha256'] for p,v in inputs.items()), 'input bytes changed')
        require(all(report['tools_after'][n]['sha256'] == v['sha256'] for n,v in before.items()), 'tool bytes changed')
        require(all(report['lean_artifacts_after'][n]['sha256'] == v['sha256'] for n,v in artifacts.items()), 'Lean bytes changed')
        require(tuple(len(report[k]) for k in ('reference','cleanup_reference','native','cleanup_native','faults','refusals')) == (12,6,24,12,6,5), 'incomplete matrix')
        report.update(status='passed', counts={k:len(report[k]) for k in ('reference','cleanup_reference','native','cleanup_native','faults','refusals')},
                      command_exits={str(code):sum(c['exit'] == code for c in report['commands']) for code in {c['exit'] for c in report['commands']}})
        exit_code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    finally:
        for path in owned:
            if path.is_file() and path.read_bytes()[:4] == b'\x7fELF':
                report['retired'].append(dict(path=str(path), **h.identity(path)))
                path.unlink()
        save()
        (out/'actual.exit').write_text(str(exit_code)+'\n')
    print('Writer uncertainty: '+report['status'])
    return exit_code


if __name__ == '__main__':
    raise SystemExit(main())
