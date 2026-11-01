#!/usr/bin/env python3
"""Actual normal word-host exports with exact declaring-module grants."""
from importlib import import_module
import json
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
support = import_module('surface.tests.libraries.multi-output.admission.candidate_run')
controls = import_module('surface.tests.libraries.multi-output.admission.fault_controls')
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def observer():
    text = controls.native_observer(1, 3)
    needle = '    puts("]}");'
    assert text.count(needle) == 1
    text = text.replace('#include <ctype.h>', '#include <ctype.h>\nextern unsigned vive_word_calls;')
    return text.replace(needle, r'    printf("],\"host_calls\":%u}\n", vive_word_calls);')


def main():
    with support.CandidateRun('normal-word-host-authority-v1', __doc__) as run:
        data = run.data
        data.update(emitted_admissions=0, ungranted_refusals=0, granted_exports=0,
                    reference_rejections=0, native_observations=0)
        run.run('compiler-version', ['clang-18', '--version'])
        run.run('lean-version', [run.lake, 'env', 'lean', '--version'], cwd=ROOT / 'core')
        host_cases = [c for c in run.corpus['cases'] if c['kind'] == 'native-export']
        assert len(host_cases) == 5
        for order in run.corpus['sources']:
            directory, source, _ = run.fixture(order, 'foreign')
            provider = directory / 'foreign.vive'
            copy = directory / 'copied-foreign.vive'
            shutil.copyfile(provider, copy)
            checked = run.cli(order + '-check', ['check'], source, provider)
            assert checked['status'] == 'checked' and checked['core_admission'] == 'not-run'
            api = run.cli(order + '-api', ['api'], source, provider, ['--entry', 'run'])
            inspected = run.inspect(order + '-inspect', source, provider)
            history = next(h for h in run.corpus['histories'] if h['order'] == order)
            # Literal valid inputs call once; invalid entry words call zero times.
            cases = [dict(c, host_calls=1 if c['inputs'][0] <= 9 else 0) for c in history['baseline']]
            cases += history['host_extra']
            assert len(cases) == 8
            for calls in ('inline', 'shared'):
                name = order + '-' + calls
                place = directory / calls
                place.mkdir()
                program, mapping = place / 'program.vive', place / 'program.map.json'
                empty = run.cli(name + '-emit', ['emit-core-export'], source, provider,
                    ['--entry', 'run', '--calls', calls, '--output', program, '--map', mapping], json_reply=False)
                assert empty == '' and mapping.is_file()
                run.run(name + '-Core-check', [support.CORE / 'vive', 'check', program])
                data['emitted_admissions'] += 1
                refused = run.run(name + '-reference-foreign', [run.lake, 'env', 'lean', '--run',
                    ROOT / 'surface/tests/results/Reference.lean', program, 'surface_export', '1'], 1, cwd=ROOT / 'core')
                assert 'reference execution does not support trusted foreign leaf' in refused
                data['reference_rejections'] += 1
                exported = None
                base = [support.CORE / 'nativeC', 'export', program, 'surface_export', 'vive_arguments']
                for case in host_cases:
                    grant = case['grant']
                    argv = base.copy()
                    if grant != 'none':
                        target = source if grant == 'source.vive' else program if grant == 'emitted.vive' else directory / grant
                        argv += ['--trust-foreign-module', target]
                    output = run.run(name + '-' + case['id'], argv, case['exit_code'], c_output=case['exit_code'] == 0)
                    if case['exit_code']:
                        assert case['expected'] in output
                        data['ungranted_refusals'] += 1
                    else:
                        exported = output
                        data['granted_exports'] += 1
                    data['cases'].append(dict(order=order, calls=calls, id=case['id'], grant=grant,
                                              expected=case['expected'], status='passed'))
                assert exported
                (place / 'generated.c').write_text(exported)
                (place / 'host.c').write_text(run.corpus['host_source'])
                (place / 'observer.c').write_text(observer())
                artifact = dict(order=order, calls=calls, source=source.read_text(), provider=provider.read_text(),
                    api=api, inspection=inspected, core=program.read_text(), mappings=json.loads(mapping.read_text()),
                    host=run.corpus['host_source'], observer=observer(), cases=cases, native=[])
                data['artifacts'].append(artifact)
                for mode, flags in MODES.items():
                    binary = place / mode
                    run.run(name + '-' + mode + '-build', ['clang-18', '-std=c11', *flags, '-I', ROOT / 'core/runtime',
                        place / 'generated.c', place / 'host.c', place / 'observer.c', '-o', binary])
                    observed = []
                    for index, case in enumerate(cases):
                        row = json.loads(run.run(name + '-' + mode + '-case-' + str(index), [binary, *map(str, case['inputs'])]))
                        assert row == case, (name, mode, case, row)
                        observed.append(row)
                        data['native_observations'] += 1
                    artifact['native'].append(dict(mode=mode, observed=observed))
                    run.save('native', name + '-' + mode)
        assert (data['emitted_admissions'], data['ungranted_refusals'], data['granted_exports'],
                data['reference_rejections'], data['native_observations']) == (4, 16, 4, 4, 96)
        assert len(data['cases']) == 20 and len(data['artifacts']) == 4
    print('PASS:16 refused grants,4 exact grants,4 Reference foreign refusals,96 native observations')


if __name__ == '__main__':
    main()
