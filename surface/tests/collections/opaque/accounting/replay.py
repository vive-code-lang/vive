#!/usr/bin/env python3
"""Replay the exact peer flat/shared sources against independent observations."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT / 'core'
VECTOR = HERE.parents[1] / 'vector'
PEER = HERE.parent / 'peer/fixture'


def corpus():
    vector = json.loads((VECTOR / 'cases.json').read_text())['cases']
    probe = json.loads((HERE / 'probe-cases.json').read_text())['cases']
    larger = []
    for index, row in enumerate(json.loads((PEER / 'cases.json').read_text())):
        valid = all(n <= 63 for n in row['input'])
        successful = int(valid and row['deny_allocation'] != 0)
        # The supplied tape supplies values; this contract independently supplies
        # allocation/release expectations for its one-capacity roundtrip.
        expected = dict(status=row['status'], words=row['words'],
            allocation_attempts=int(valid), requested_bytes=[8] if valid else [],
            successful_allocations=successful, released_blocks=successful, live_blocks=0)
        larger.append(dict(id=str(index), inputs=row['input'],
                           deny_allocation=row['deny_allocation'], expected=expected))
    return dict(application=vector, probe=probe, larger_roundtrip=larger)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--clang', required=True)
    parser.add_argument('--gcc', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--core-controls', action='store_true')
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    clang, gcc = (Path(shutil.which(name)).absolute() for name in (args.clang, args.gcc))
    env = {**os.environ, 'PATH': str(lake.parent)+os.pathsep+os.environ['PATH'],
           'LEAN_NUM_THREADS': '1', 'VIVE_STDLIB': str(CORE / 'std')}
    cases = corpus()
    record = dict(status='running', contract_freeze='fbd418e1',
        treatment='core-direct' if args.core_controls else 'surface-flat-shared',
        core_tools_built_from=args.core_tools_built_from, commands=[],
        reference={}, native={}, comparisons=[], controls=[])

    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        temporary = args.report.with_suffix('.tmp')
        temporary.write_text(json.dumps(record, indent=2)+'\n')
        temporary.replace(args.report)

    def state():
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=ROOT,
                       capture_output=True, check=True)
        return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()

    def run(label, argv, data=None, artifact=False):
        result = subprocess.run(list(map(str, argv)), input=data, cwd=CORE, env=env,
                                text=True, capture_output=True, timeout=180)
        (out / (label+'.stdout')).write_text(result.stdout)
        (out / (label+'.stderr')).write_text(result.stderr)
        record['commands'].append(dict(label=label, argv=list(map(str, argv)),
            exit_code=result.returncode, stderr=result.stderr,
            stdout_bytes=len(result.stdout.encode()),
            stdout='Generated source remains outside Git' if artifact else result.stdout))
        save()
        if result.returncode:
            raise RuntimeError(label+': '+result.stderr[-2000:])
        return result.stdout

    def emit(label, source, client, mode):
        lowered = out / (label+'.vive')
        run(label+'-emit', [ROOT / 'surface/vive', 'emit-core-export', source,
            '--entry', 'larger' if client == 'larger_roundtrip' else 'run',
            '--calls', mode, '--core-library', CORE / 'std/owned_vector.vive',
            '--core-query', 'compiled', '--lake', lake, '--output', lowered])
        return lowered

    def reference(label, lowered, client, selected):
        fixture = VECTOR if client == 'application' else PEER
        operands = [','.join(map(str, c['inputs']))+'/'+str(c['deny_allocation']) for c in selected]
        rows = [json.loads(line) for line in run(label, [lake, 'env', 'lean', '--run',
            fixture / 'Reference.lean', lowered, *operands]).splitlines()]
        assert len(rows) == len(selected)
        return rows

    def compile_and_run(label, lowered, client, selected, profiles):
        folder = out / label
        folder.mkdir()
        unit = run(label+'-export', [CORE / '.lake/build/bin/nativeC', 'export',
            lowered, 'surface_export', 'vive_vector'], artifact=True)
        (folder / 'unit.c').write_text(unit)
        shutil.copyfile((VECTOR if client == 'application' else PEER) / 'observer.c', folder / 'observer.c')
        tape = ''.join(' '.join(map(str, c['inputs']+[c['deny_allocation']]))+'\n' for c in selected)
        observations = {}
        for profile, flags in profiles.items():
            binary = folder / profile
            run(label+'-'+profile+'-cc', [*flags, '-std=c11', '-I', CORE / 'runtime',
                folder / 'observer.c', '-o', binary])
            observations[profile] = [json.loads(line) for line in run(
                label+'-'+profile, [binary], data=tape).splitlines()]
            assert len(observations[profile]) == len(selected)
            if profile == 'sanitized':
                assert record['commands'][-1]['stderr'] == ''
        return unit, observations

    def expected_reference(case):
        expected = case['expected']
        return {k: expected[k] for k in ('status', 'words', 'allocation_attempts')} | dict(elements_held=0, fault=None)

    save()
    try:
        record['source_start'] = state()
        run('core-source', ['git', 'diff', '--exit-code', args.core_tools_built_from, '--', '.'])
        for name, cc in [('clang', clang), ('gcc', gcc)]:
            record[name] = run(name+'-version', [cc, '--version']).splitlines()[0]
        profiles = dict(clang_O0=[clang, '-O0'], clang_O2=[clang, '-O2'],
                        gcc_O2=[gcc, '-O2'], sanitized=[clang, '-O1', '-g',
                        '-fsanitize=address,undefined', '-fno-omit-frame-pointer'])
        for client, selected in cases.items():
            for mode in (('direct',) if args.core_controls else ('inline', 'shared')):
                products = {}
                for arm in (('core',) if args.core_controls else ('single', 'shared')):
                    label = client+'-'+mode+'-'+arm
                    if args.core_controls:
                        lowered = VECTOR / 'core-direct.vive' if client == 'application' else HERE / 'core' / (client+'.vive')
                    else:
                        lowered = emit(label, HERE / arm / (client+'.vive'), client, mode)
                    run(label+'-admit', [CORE / '.lake/build/bin/vive', 'check', lowered])
                    rows = reference(label+'-reference', lowered, client, selected)
                    assert rows == [expected_reference(c) for c in selected], label
                    record['reference'][label] = rows
                    unit, observations = compile_and_run(label, lowered, client, selected, profiles)
                    for profile, actual in observations.items():
                        assert actual == [c['expected'] for c in selected], (label, profile)
                        record['native'][label+'-'+profile] = actual
                    products[arm] = (lowered.read_text(), unit)
                    save()
                if not args.core_controls:
                    assert products['single'] == products['shared'], (client, mode, 'products differ')
                    record['comparisons'].append(dict(client=client, calls=mode, core_equal=True, c_equal=True))
                # One real, admitted wrong-policy program per client/call mode.
                label = client+'-'+mode+'-mutant'
                if args.core_controls:
                    text = re.sub(r'(?m)^import (\S*owned_vector\.vive)$',
                        'import '+os.path.relpath(CORE / 'std/owned_vector.vive', out), products['core'][0])
                    before, after, case = {
                        'application': ('  select.eq head drained 0 item head', '  set head 0',
                                        next((c for c in selected if c['id'] == 'one'), None)),
                        'probe': ('  set tag 0', '  set value 0\n  set tag 0',
                                  next((c for c in selected if c['id'] == '42-1--1'), None)),
                        'larger_roundtrip': ('  select.lt chosen first second second first', '  set chosen first',
                                  next((c for c in selected if c['inputs'] == [0, 5] and c['deny_allocation'] == -1), None)),
                    }[client]
                    assert text.count(before) == 1 and case is not None
                    lowered = out / (label+'.vive')
                    lowered.write_text(text.replace(before, after))
                    wrong_words = [0, 2, 0, 1] if client == 'application' else [0, 0]
                elif client == 'larger_roundtrip':
                    source = out / (label+'.surface.vive')
                    text = (HERE / 'single' / (client+'.vive')).read_text()
                    assert text.count('if first < second') == 1
                    source.write_text(text.replace('if first < second', 'if first < first'))
                    lowered = emit(label, source, client, mode)
                    case = next(c for c in selected if c['inputs'] == [0, 5] and c['deny_allocation'] == -1)
                    wrong_words = [0, 0]
                else:
                    text = products['single'][0]
                    matches = list(re.finditer(r'call vector_pop<word> (\w+) (\w+) -> (\w+) (\w+)', text))
                    assert len(matches) == 1
                    _, item, ok, _ = matches[0].groups()
                    assert text.count(ok+':\n') == 1
                    lowered = out / (label+'.vive')
                    lowered.write_text(text.replace(ok+':\n', ok+':\n  set '+item+' 0\n'))
                    case = next(c for c in selected if c['id'] == ('one' if client == 'application' else '42-1--1'))
                    wrong_words = [0, 0, 0, 1] if client == 'application' else [0, 0]
                run(label+'-admit', [CORE / '.lake/build/bin/vive', 'check', lowered])
                ref = reference(label+'-reference', lowered, client, [case])[0]
                _, native = compile_and_run(label, lowered, client, [case], dict(clang_O2=[clang, '-O2']))
                observed = native['clang_O2'][0]
                assert wrong_words != case['expected']['words']
                assert observed == case['expected'] | dict(words=wrong_words)
                assert ref == expected_reference(case) | dict(words=wrong_words)
                record['controls'].append(dict(client=client, calls=mode, case=case['id'],
                    admitted=True, detected=True, reference=ref, native=observed))
                save()
                print(client, mode, 'matched and executed', flush=True)
        record['source_end'] = state()
        assert record['source_start'] == record['source_end']
        record.update(status='passed', reference_count=sum(map(len, record['reference'].values())),
            native_count=sum(map(len, record['native'].values())),
            limits='Visible flat/shared Surface comparison only; no whole-agent, direct-Core aggregate, performance or native-proof claim.')
    except Exception as error:
        record.update(status='failed', error=str(error))
        raise
    finally:
        save()


if __name__ == '__main__':
    main()
