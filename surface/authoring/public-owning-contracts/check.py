"""Matched finite behavior for equally factored Source and handwritten Core."""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PACKET = ROOT/'surface/tests/modules/public-owning-contracts'
PRIOR = ROOT/'surface/tests/resources/buffered-writer/uncertainty'
REFERENCE = ROOT/'surface/tests/host-ordering/HostReference.lean'

# Frozen independent input guards: each individual invalid value must refuse
# before acquisition, even when the selected policy would ignore that input.
INVALID = [('byte-a-256', [256,33,0,0]), ('byte-b-256', [17,256,0,0]),
           ('bool-2', [17,33,2,0]), ('guard-2', [17,33,0,2])]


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
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    if not args.output.is_absolute():
        parser.error('--output must be an absolute fresh directory')
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    groups = ('reference', 'alternate_reference', 'cleanup_reference', 'invalid_reference',
              'native', 'alternate_native', 'cleanup_native', 'invalid_native', 'faults',
              'scripted_reference', 'scripted_native')
    report = dict(status='running', commands=[], retired=[], **{key: [] for key in groups})
    owned, code = [], 1

    def save():
        temporary = out/'report.next.json'
        temporary.write_text(json.dumps(report, indent=2)+'\n')
        temporary.replace(out/'report.json')

    def git(*argv):
        return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()

    try:
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        require(args.lake.is_absolute() and args.lake.is_file(), 'absolute Lake required')
        cc = shutil.which(args.cc)
        require(cc, 'system C compiler required')
        tools = {name: ROOT/'core/.lake/build/bin'/name
                 for name in ('vive', 'nativeC', 'declarations', 'surfaceCompiler')}
        tools['cc'] = Path(cc)
        tool_stats = {name: (p.stat().st_size, p.stat().st_mtime_ns) for name, p in tools.items()}
        env = dict(os.environ, PATH=os.environ.get('PATH', '')+os.pathsep+str(args.lake.parent))
        paths = [HERE/'check.py', HERE/'sources.py', HERE/'FACTORED-CONTROL.md',
                 *sorted((HERE/'controls').glob('*.vive')), PACKET/'sources.py', PACKET/'check.py',
                 ROOT/'surface/authoring/consuming-variants/fused-source.vive', REFERENCE]
        paths += [PRIOR/name for name in ('CASES.json', 'WIRE.json', 'CLEANUP-CONTROLS.json',
                  'model.py', 'check.py', 'provider.vive', 'writer_actor.c', 'writer_actor.h', 'host.c')]
        require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core', *paths),
                'guarded sources must be clean')
        input_stats = {str(p): (p.stat().st_size, p.stat().st_mtime_ns) for p in paths}
        report.update(revision=revision, cc=cc,
            inputs={str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
            scope='Six treatments: two explicit policies, each through Source inline/shared and independently authored Core. Six original histories and three separate cleanup controls are informed reuse. Four invalid inputs, CloseErr7 scripted score-only, and discardErr7 scripted score-only remain distinct. Three reused Unknown replay faults repeat per treatment. No all-policy, static-refinement/normal-edit parity, native theorem, token or complete cost claim.',
            build='Prebuilt tool size/mtime, selected input identity and HEAD guards; no full build/import-closure provenance.')

        def guard():
            require(git('rev-parse', 'HEAD') == revision, 'HEAD changed')
            require(all((p.stat().st_size, p.stat().st_mtime_ns) == tool_stats[name]
                        for name, p in tools.items()), 'tool changed')
            require(all((Path(p).stat().st_size, Path(p).stat().st_mtime_ns) == value
                        for p, value in input_stats.items()), 'input changed')

        def run(label, argv, expected=0):
            guard()
            command = list(map(str, argv))
            result = subprocess.run(command, cwd=ROOT/'core', env=env,
                capture_output=True, text=True, timeout=600)
            report['commands'].append(dict(label=label, argv=command, expected=expected,
                exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
            save()
            require(result.returncode == expected, label+': unexpected exit '+str(result.returncode))
            guard()
            return result.stdout

        source_recipe = module('factored_source_recipe', HERE/'sources.py')
        public = module('public_writer_oracles', PACKET/'check.py')
        prior = module('writer_observer', PRIOR/'check.py')
        model = module('writer_stimuli_model', PRIOR/'model.py')
        for name, pin in (('CASES.json', 'ad72cdb1a'), ('WIRE.json', 'ad72cdb1a'),
                          ('CLEANUP-CONTROLS.json', '58f0c8d1d')):
            path = PRIOR/name
            require(path.read_bytes() == subprocess.check_output(['git', 'show',
                pin+':'+str(path.relative_to(ROOT))], cwd=ROOT), 'frozen cohort changed: '+name)
        cases = json.loads((PRIOR/'CASES.json').read_text())['rows']
        wires = json.loads((PRIOR/'WIRE.json').read_text())['rows']
        controls = json.loads((PRIOR/'CLEANUP-CONTROLS.json').read_text())['rows']
        require(len(cases) == 6 and len(controls) == 3, 'cohort changed')
        source_dir = out/'source'
        source_dir.mkdir()
        source_roots = source_recipe.materialize(source_dir)
        actual_provider = PRIOR/'provider.vive'
        before_snapshot = json.loads(run('provider-before',
            [tools['declarations'], '--snapshot', actual_provider]))
        report['apis'] = {}
        for policy, source in source_roots.items():
            api = json.loads(run(policy+'-api', [ROOT/'surface/vive', 'api', source,
                '--entry', 'run', '--core-library', actual_provider, '--core-query', 'compiled',
                '--lake', args.lake]))
            require(api['functions'] == {'run': dict(parameters=[['a','writer_contract.Byte'],
                ['b','writer_contract.Byte'], ['should_resolve','Bool'],
                ['guard','writer_policy.Guard']], result='writer_policy.Score')}, 'Source scalar API differs')
            require(not any(key in api for key in ('resources', 'sums', 'records')), 'Source owner escaped scalar API')
            report['apis'][policy] = api
        core_library = (HERE/'controls/core-library.vive').read_text()
        old_import = 'import ../../../tests/resources/buffered-writer/uncertainty/provider.vive'
        require(core_library.count(old_import) == 1, 'one Core provider import required')

        def program(label, directory, treatment, provider):
            policy, mode = treatment
            if mode == 'core':
                library = core_library.replace(old_import,
                    'import '+Path(os.path.relpath(provider, directory)).as_posix(), 1)
                (directory/'core-library.vive').write_text(library)
                target = directory/('core-'+policy+'.vive')
                target.write_text((HERE/'controls'/target.name).read_text())
                entry = 'run'
            else:
                target, entry = directory/'program.vive', 'surface_export'
                run(label+'-Surface', [ROOT/'surface/vive', 'emit-core-export', source_roots[policy],
                    '--entry', 'run', '--calls', mode, '--core-library', provider,
                    '--core-query', 'compiled', '--lake', args.lake, '--output', target])
            run(label+'-Core', [tools['vive'], 'check', target])
            return target, entry

        def reference(label, directory, core, entry, inputs, expected):
            tape = directory/(label+'-input.json')
            tape.write_text(json.dumps([dict(id=label, procedure=entry,
                inputs=[dict(kind='word', value=int(v)) for v in inputs])])+'\n')
            observed = json.loads(run(label+'-Reference',
                [args.lake, 'env', 'lean', '--run', REFERENCE, core, tape]))
            require(len(observed) == 1 and (observed[0]['id'], observed[0]['ok'],
                observed[0]['words'], observed[0]['elements_held']) ==
                (label, expected['ok'], expected['words'], 0), label+': Reference differs')
            return observed[0]

        def compile_actor(label, directory, c, opt, replay=False):
            binary = directory/('native-O'+opt+('-replay' if replay else ''))
            owned.append(binary)
            run(label+'-cc'+opt+('-replay' if replay else ''), [cc, '-std=c11',
                '-D_POSIX_C_SOURCE=200809L', '-O'+opt, '-I', ROOT/'core/runtime', '-I', PRIOR,
                '-include', PRIOR/'writer_actor.h', *(['-DRELEASE_REPLAY'] if replay else []),
                c, PRIOR/'writer_actor.c', PRIOR/'host.c', '-o', binary])
            return binary

        treatments = [(policy, mode) for policy in ('retry', 'discard')
                      for mode in ('inline', 'shared', 'core')]
        for treatment in treatments:
            policy, mode = treatment
            label = policy+'-'+mode
            work = out/label
            work.mkdir()
            core, entry = program(label+'-native', work, treatment, actual_provider)
            c = work/'native.c'
            c.write_text(run(label+'-nativeC', [tools['nativeC'], 'export', core, entry,
                'vive_writer_run', '--trust-foreign-module', actual_provider]))
            run(label+'-missing-grant', [tools['nativeC'], 'export', core, entry,
                'vive_writer_run'], expected=1)
            require('requires host trust for declaring module' in report['commands'][-1]['stderr'],
                    'unrelated missing-grant refusal')
            for i, row in enumerate(cases+controls):
                study = work/row['id']
                study.mkdir()
                provider = study/'provider.vive'
                actions = row['actions'] if i < 6 else cases[2 if i == 8 else 0]['actions']
                provider.write_text(model.source(actions, core_refusal=i == 7, invalid_payload=i == 8))
                trial, selected = program(label+'-'+row['id'], study, treatment, provider)
                wire = wires[i] if i < 6 else dict(ok=False, words=[])
                alternate = policy == 'discard' and i == 1
                if alternate:
                    wire = public.ALTERNATE_WIRE
                observed = reference(label+'-'+row['id'], study, trial, selected, row['inputs'], wire)
                key = 'alternate_reference' if alternate else 'reference' if i < 6 else 'cleanup_reference'
                report[key].append(dict(policy=policy, mode=mode,
                    id=public.ALTERNATE['id'] if alternate else row['id'],
                    stimulus_id=row['id'], observed=observed))
            invalid = work/'invalid'
            invalid.mkdir()
            provider = invalid/'provider.vive'
            provider.write_text(model.source(cases[0]['actions']))
            trial, selected = program(label+'-invalid', invalid, treatment, provider)
            for identity, inputs in INVALID:
                observed = reference(label+'-'+identity, invalid, trial, selected, inputs,
                                     dict(ok=False, words=[]))
                report['invalid_reference'].append(dict(policy=policy, mode=mode, id=identity, observed=observed))
            for opt in ('0', '2'):
                binary = compile_actor(label, work, c, opt)
                for i, row in enumerate(cases+controls):
                    observed = json.loads(run(label+'-O'+opt+'-'+row['id'],
                        [binary, i, *map(int, row['inputs'])]))
                    alternate = policy == 'discard' and i == 1
                    key = 'alternate_native' if alternate else 'native' if i < 6 else 'cleanup_native'
                    report[key].append(dict(policy=policy, mode=mode, opt=opt,
                        id=public.ALTERNATE['id'] if alternate else row['id'],
                        stimulus_id=row['id'], observed=observed))
                    save()
                    if i < 6:
                        expected, wire = (public.ALTERNATE, public.ALTERNATE_WIRE) if policy == 'discard' and i == 1 else (row, wires[i])
                        prior.compare_native(observed, expected, wire)
                        if policy == 'discard' and i == 1:
                            require(observed['actor']['discarded'] == [33], 'discarded suffix differs')
                    else:
                        actor = observed['actor']
                        require((observed['ok'], observed['words'], observed['raw_words']) ==
                            (False, [], [987654321]), 'cleanup publication differs')
                        require((actor['sink'], actor['final_live'], actor['phase'], actor['terminal_count'],
                            actor['counts']['close_attempts'], actor['counts']['closes']) ==
                            ([], False, 'Dead', 1, 1, 1), 'cleanup settlement differs')
                        for key in ('flush_outcome_calls', 'dirty_discard_calls', 'unknown_release_calls'):
                            require(actor['counts'][key] == row['expected'][key], 'cleanup '+key)
                for identity, inputs in INVALID:
                    observed = json.loads(run(label+'-O'+opt+'-'+identity, [binary, 0, *inputs]))
                    actor = observed['actor']
                    require((observed['ok'], observed['words'], observed['raw_words']) ==
                        (False, [], [987654321]), 'invalid input published output')
                    require((actor['events'], actor['sink'], actor['queue'], actor['phase'],
                        actor['final_live'], actor['terminal_count'], actor['file_observed']) ==
                        ([], [], [], 'Absent', False, 0, False), 'invalid input acquired a resource')
                    require(all(actor['counts'][key] == 0 for key in
                        ('open_attempts', 'queue_calls', 'flush_outcome_calls', 'close_attempts', 'closes')),
                        'invalid input performed an operation')
                    report['invalid_native'].append(dict(policy=policy, mode=mode, opt=opt, id=identity, observed=observed))
            binary = compile_actor(label, work, c, '2', replay=True)
            for i in (2, 3, 4):
                observed = json.loads(run(label+'-replay-'+cases[i]['id'],
                    [binary, i, *map(int, cases[i]['inputs'])]))
                require((observed['ok'], observed['words']) ==
                    (wires[i]['ok'], wires[i]['words']), 'fault changed public result')
                require(observed['actor']['sink'] != cases[i]['expected']['sink'], 'fault did not change file bytes')
                try:
                    prior.compare_native(observed, cases[i], wires[i])
                except ValueError as detected:
                    report['faults'].append(dict(policy=policy, mode=mode,
                        id=cases[i]['id'], detected=str(detected), observed=observed))
                else:
                    raise ValueError('same-score replay fault escaped observer')

            holdouts = [('close-err7', 0, 'close', 2125824)]
            if policy == 'discard':
                holdouts.append(('discard-err7', 1, 'discard', 2912704))
            for identity, index, terminal, score in holdouts:
                study = work/identity
                study.mkdir()
                actions = deepcopy(cases[index]['actions'])
                actions[terminal] = {'err': 7}
                provider = study/'provider.vive'
                provider.write_text(model.source(actions))
                trial, selected = program(label+'-'+identity, study, treatment, provider)
                observed = reference(label+'-'+identity, study, trial, selected, [17,33,0,0],
                                     dict(ok=True, words=[score]))
                report['scripted_reference'].append(dict(policy=policy, mode=mode,
                    id=identity, observed=observed, scope='score-only'))
                scripted = study/'scripted.c'
                scripted.write_text(run(label+'-'+identity+'-nativeC',
                    [tools['nativeC'], 'export', trial, selected, 'vive_writer_run']))
                host = study/'main.c'
                host.write_text('#include <stdbool.h>\n#include <stdint.h>\n#include <inttypes.h>\n#include <stdio.h>\n'
                    'extern bool vive_writer_run(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);\n'
                    'int main(void){uint64_t value=987654321;bool ok=vive_writer_run(17,33,0,0,&value);'
                    'printf("%u %" PRIu64 "\\n",(unsigned)ok,value);return 0;}\n')
                for opt in ('0', '2'):
                    binary = study/('native-O'+opt)
                    owned.append(binary)
                    run(label+'-'+identity+'-cc'+opt, [cc, '-std=c11', '-O'+opt,
                        '-I', ROOT/'core/runtime', scripted, host, '-o', binary])
                    observed = run(label+'-'+identity+'-native'+opt, [binary]).strip()
                    require(observed == '1 '+str(score), 'scripted native score differs')
                    report['scripted_native'].append(dict(policy=policy, mode=mode,
                        opt=opt, id=identity, observed=observed, scope='scripted score-only; no file/event telemetry'))
        require(before_snapshot == json.loads(run('provider-after',
            [tools['declarations'], '--snapshot', actual_provider])), 'provider changed')
        require(tuple(len(report[key]) for key in groups) ==
                (33,3,18,24,66,6,36,48,18,9,18), 'incomplete matched matrix')
        report.update(status='passed', counts={key: len(report[key]) for key in groups},
            command_exits={str(value): sum(row['exit'] == value for row in report['commands'])
                           for value in {row['exit'] for row in report['commands']}})
        code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    finally:
        for binary in owned:
            if binary.is_file():
                info = binary.stat()
                report['retired'].append(dict(path=str(binary), bytes=info.st_size,
                                              allocated=info.st_blocks*512))
                binary.unlink()
        save()
        (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key: report.get(key) for key in ('status', 'failure', 'counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
