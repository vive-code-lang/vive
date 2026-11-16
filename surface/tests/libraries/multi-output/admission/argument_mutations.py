#!/usr/bin/env python3
"""Detect the frozen argument wrapper/provider mistakes using unchanged literals."""
import argparse
from importlib import import_module
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
from surface.tests.cross_layer.processes import run_process
from surface.tests.cross_layer.word_arities import MODES
factory = import_module('surface.tests.libraries.multi-output.admission.argument_sources')
observer = import_module('surface.tests.libraries.multi-output.admission.argument_observer')


def mutate(program, provider, kind, family):
    rows = program.splitlines()
    if kind == 'provider-omission':
        body = provider.splitlines()
        index = body.index('  mul scratch n15 16') + 1
        assert body[index] == '  add total total scratch'
        body.pop(index)
        return program, '\n'.join(body) + '\n'
    if kind == 'retained-return':
        start = next(i for i, row in enumerate(rows) if row.startswith('proc surface_export '))
        stop = next(i for i in range(start+1, len(rows)) if rows[i] == 'end')
        output, = re.findall(r'\b(\w+)\?:word', rows[start].split(' ok ', 1)[0])
        returns = [i for i in range(start, stop) if rows[i].strip() == 'return ok']
        assert returns
        for index in reversed(returns):
            rows.insert(index, '  set ' + output + ' 0')
    else:
        index, = [i for i, row in enumerate(rows) if row.strip().startswith('call deliver ')]
        prefix, labels = rows[index].split(' -> ', 1)
        actuals = prefix.split()[2:]
        _, order = factory.fields(family)
        assert len(actuals) == len(order)
        first = order.index('n0')
        if kind == 'input-permutation':
            last = order.index('n6')
            actuals[first], actuals[last] = actuals[last], actuals[first]
            rows[index] = '  call deliver ' + ' '.join(actuals) + ' -> ' + labels
        else:
            assert kind == 'zero-snapshot'
            rows.insert(index, '  set ' + actuals[first] + ' 0')
    changed = '\n'.join(rows) + '\n'
    assert changed != program
    return changed, provider


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    core, lake = ROOT / 'core', args.lake.absolute()

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    pin, built = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from)
    guarded = ['core', 'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT)),
               'surface/tests/cross_layer/processes.py', 'surface/tests/results/Reference.lean']
    assert not git('status', '--porcelain', '--', *guarded) and not git('diff', built, pin, '--', 'core')
    families = {f['id']: f for f in json.loads((HERE / 'arguments.json').read_text())['families']}
    manifest = json.loads((HERE / 'argument-mutants.json').read_text())
    data = dict(status='running', route='admitted-word-argument-mutations-v1', source_revision=pin, storage_compiler_revision=LAST_PYTHON,
                core_tools_built_from=built, source_dirty=False, normal_admission=False,
                oracle_freeze='cc6a9b0a', mutation_freeze='fa551ea1', commands=[], programs=[], runs=[],
                reference_observations=0, native_observations=0,
                scope='Three wrapper mistakes and one provider-algorithm mistake; not a compiler promise to infer provider meaning. Original source maps describe the original wrapper. No normal admission or proof claim.')

    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(data, indent=2) + '\n')
        temporary.replace(out / 'report.json')

    def run(label, argv, *, cwd=ROOT, emission=False):
        try:
            result = run_process(argv, cwd=cwd, timeout=180,
                                 env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        except subprocess.TimeoutExpired as error:
            data['commands'].append(dict(label=label, argv=[norm(a) for a in argv], outcome='timeout',
                partial_stdout=norm(error.stdout or ''), partial_stderr=norm(error.stderr or '')))
            save()
            raise
        row = dict(label=label, argv=[norm(a) for a in argv], cwd=norm(cwd),
                   exit_code=result.returncode, stderr=norm(result.stderr))
        row.update(stdout_bytes=len(result.stdout.encode())) if emission else row.update(stdout=norm(result.stdout))
        data['commands'].append(row)
        save()
        assert result.returncode == 0 and not result.stderr, (label, result.stdout, result.stderr)
        return result.stdout

    save()
    try:
        run('compiler-version', ['clang-18', '--version'])
        run('lean-version', [lake, 'env', 'lean', '--version'], cwd=core)
        for mutation in manifest['mutants']:
            family = families[mutation['family']]
            directory = out / mutation['id']
            directory.mkdir()
            provider = directory / 'provider.vive'
            original_provider = factory.provider(family)
            provider.write_text(original_provider)
            source = directory / 'source.vive'
            source.write_text(factory.source(family))
            interface = directory / 'interface.json'
            interface.write_text(run(mutation['id']+'-declarations', [core/'.lake/build/bin/declarations', provider]))
            case = next(c for c in family['cases'] if c['id'] == mutation['case'])
            intended = dict(inputs=case['inputs'], ok=not case.get('trap', False), words=case.get('words', []), fault=None)
            assert intended == mutation['intended'] and intended != mutation['mutated']
            for storage in ('ordinary', 'temporary', 'lazy'):
                for calls in ('inline', 'shared'):
                    name = '-'.join((mutation['id'], storage, calls))
                    place = directory / (storage+'-'+calls)
                    place.mkdir()
                    program = place / 'program.vive'
                    receipt = json.loads(run(name+'-emit', [sys.executable, HERE.parent/'emit.py', source,
                        '--provider', provider, '--interface', interface, '--entry', mutation['entry'],
                        '--calls', calls, '--storage', storage, '--output', program]))
                    assert receipt['status'] == 'experimental-structured-word-emission'
                    assert receipt['public_admission'] is False and receipt['source'] == source.read_text()
                    assert receipt['inputs'] == len(case['inputs'])
                    assert receipt['outputs'] == (1 if mutation['entry'] == 'ignore' else family['width'])
                    original = program.read_text()
                    changed, changed_provider = mutate(original, original_provider, mutation['kind'], family)
                    program.write_text(changed)
                    provider.write_text(changed_provider)
                    data['programs'].append(dict(subject=name, mutation=mutation['id'], scope=mutation['scope'],
                        family=family['id'], entry=mutation['entry'], storage=storage, calls=calls,
                        source=source.read_text(), api=receipt['api'], inputs=receipt['inputs'], outputs=receipt['outputs'],
                        ordinary_core=original, mutated_core=changed, ordinary_provider=original_provider,
                        mutated_provider=changed_provider, ordinary_mappings=receipt['mappings']))
                    run(name+'-check', [core/'.lake/build/bin/vive', 'check', program])
                    observed = json.loads(run(name+'-reference', [lake, 'env', 'lean', '--run',
                        ROOT/'surface/tests/results/Reference.lean', program, 'surface_export',
                        ','.join(map(str, case['inputs'])) if case['inputs'] else '-'], cwd=core))
                    assert observed == mutation['mutated'] and observed != intended, (name, observed, mutation)
                    data['runs'].append(dict(receiver='reference', subject=name, case=case, intended=intended, observed=observed, detected=True))
                    data['reference_observations'] += 1
                    generated = place / 'generated.c'
                    generated.write_text(run(name+'-export', [core/'.lake/build/bin/nativeC', 'export', program,
                                                            'surface_export', 'vive_arguments'], emission=True))
                    caller = place / 'observer.c'
                    caller.write_text(observer.render(receipt['inputs'], receipt['outputs']))
                    for mode, flags in MODES.items():
                        binary = place / mode
                        run(name+'-'+mode+'-build', ['clang-18', '-std=c11', *flags, '-I', core/'runtime', generated, caller, '-o', binary])
                        actual = json.loads(run(name+'-'+mode, [binary, *case['inputs']]))
                        assert actual == observed and actual != intended
                        data['runs'].append(dict(receiver='native', subject=name, mode=mode, case=case,
                                                 intended=intended, observed=actual, detected=True))
                        data['native_observations'] += 1
                    save()
        assert data['reference_observations'] == 24 and data['native_observations'] == 72 and len(data['programs']) == 24
        assert git('rev-parse', 'HEAD') == pin and not git('status', '--porcelain', '--', *guarded)
        data['status'] = 'passed'
        save()
        print('PASS:24 Reference/72 native admitted argument behavior mutations detected')
    except BaseException:
        data['status'] = 'failed'
        save()
        raise


if __name__ == '__main__':
    main()
