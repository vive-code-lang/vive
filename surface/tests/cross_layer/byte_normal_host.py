#!/usr/bin/env python3
"""Actual normal byte exports retain exact grants, call counts and host admission."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.byte_normal_support import CORE, FAMILY, HERE, MODES, NormalByteRun


def main():
    with NormalByteRun('normal-source-byte-host-v1') as run:
        data = run.data
        data.update(core_admissions=0, refused_grants=0, exact_exports=0, reference_refusals=0,
                    native_observations=0, alias_observations=0, empty_null_observations=0,
                    artifacts=[], observations=[])
        run.run('clang-version', ['clang-18', '--version'])
        run.run('lean-version', [run.lake, 'env', 'lean', '--version'], cwd=ROOT / 'core')
        hostdir = HERE / 'host'
        for calls in run.host['call_strategies']:
            directory, source, provider = run.host_fixture(calls)
            unrelated = directory / 'unrelated.vive'
            unrelated.write_text('import storage\n')
            run.run(calls + '-provider-check', [CORE / 'vive', 'check', provider])
            projection = json.loads(run.run(calls + '-provider-query', [CORE / 'declarations', provider]))
            for entry, rows in run.host['histories'].items():
                run.unchanged()
                label = calls + '-' + entry
                place = directory / entry
                place.mkdir()
                program, mapping = place / 'program.vive', place / 'program.map.json'
                api = run.cli(label + '-api', ['api'], source, provider, ['--entry', entry])
                assert api['profile'] == 'scalar-0-readonly-bytes'
                assert run.cli(label + '-emit', ['emit-core-export'], source, provider,
                    ['--entry', entry, '--calls', calls, '--output', program, '--map', mapping], json_reply=False) == ''
                run.run(label + '-check', [CORE / 'vive', 'check', program])
                data['core_admissions'] += 1
                reference = place / 'reference.json'
                reference.write_text(json.dumps([dict(bytes=[1, 2, 3, 4], inputs=[1, 3], ok=True,
                    words=[1] if entry == 'ignore' else [1, 4] if entry == 'whole' else [1, 2])]) + '\n')
                rejected = run.run(label + '-reference-foreign', [run.lake, 'env', 'lean', '--run',
                    FAMILY / 'av1/Reference.lean', program, 'surface_export', reference], 1, cwd=ROOT / 'core')
                assert 'reference execution does not support trusted foreign leaf' in rejected
                data['reference_refusals'] += 1
                generated = None
                for grant in run.host['grants']:
                    argv = [CORE / 'nativeC', 'export', program, 'surface_export', 'vive_window']
                    if grant['module'] is not None:
                        argv += ['--trust-foreign-module', directory / grant['module']]
                    output = run.run(label + '-grant-' + grant['id'], argv, 0 if grant['accepted'] else 1)
                    if grant['accepted']:
                        generated = output
                        data['exact_exports'] += 1
                    else:
                        assert "foreign symbol 'vive_byte_probe' requires host trust for declaring module" in output
                        data['refused_grants'] += 1
                    data['cases'].append(dict(subject=label, grant=grant, accepted=grant['accepted']))
                assert generated is not None
                c = place / 'generated.c'
                c.write_text(generated)
                data['artifacts'].append(dict(subject=label, source=source.read_text(),
                    provider=provider.read_text(), leaf=(directory / 'leaf.vive').read_text(),
                    interface=projection, api=api, core=run.norm(program.read_text()),
                    map=json.loads(mapping.read_text()), host=(directory / 'provider.c').read_text(),
                    observer=(hostdir / 'observer.c').read_text(), aliases=(hostdir / 'aliases.c').read_text()))
                for mode, flags in MODES.items():
                    binary = place / mode
                    run.run(label + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                        '-DOUTPUT_WORDS=' + ('1' if entry == 'ignore' else '2'), '-I', ROOT / 'core/runtime',
                        c, directory / 'provider.c', hostdir / 'observer.c', '-o', binary])
                    for placement in run.host['guard_placements']:
                        for row in rows:
                            observed = json.loads(run.run(label + '-' + mode + '-' + placement + '-' + row['id'],
                                [binary, row['hex'], *map(str, row['inputs']), placement]))
                            assert observed == dict(ok=row['ok'], words=row['words'], host_calls=row['host_calls'])
                            data['observations'].append(dict(subject=label, mode=mode, placement=placement,
                                case=row['id'], receiver='native', observed=observed))
                            data['native_observations'] += 1
                    if entry != 'whole':
                        empty, = [r for r in rows if r['id'] == 'empty']
                        observed = json.loads(run.run(label + '-' + mode + '-null-empty',
                            [binary, '', '0', '0', 'null']))
                        assert observed == dict(ok=empty['ok'], words=empty['words'], host_calls=empty['host_calls'])
                        data['observations'].append(dict(subject=label, mode=mode, receiver='null-empty', observed=observed))
                        data['empty_null_observations'] += 1
                    if entry == 'whole':
                        alias_c = place / 'alias-export.c'
                        alias_c.write_text(run.run(label + '-' + mode + '-alias-export', [CORE / 'nativeC',
                            'export', program, 'surface_export', 'vive_alias', '--trust-foreign-module', directory / 'leaf.vive']))
                        alias_binary = place / ('aliases-' + mode)
                        run.run(label + '-' + mode + '-alias-build', ['clang-18', '-std=c11', *flags,
                            '-I', ROOT / 'core/runtime', alias_c, directory / 'provider.c', hostdir / 'aliases.c',
                            '-o', alias_binary])
                        for index, row in enumerate(run.contract['host_aliases']):
                            observed = json.loads(run.run(label + '-' + mode + '-alias-' + row['id'],
                                [alias_binary, str(index)]))
                            assert observed == dict(ok=row['ok'], words=row['words'], host_calls=int(row['ok']))
                            data['observations'].append(dict(subject=label, mode=mode, receiver='alias',
                                case=row['id'], observed=observed))
                            data['alias_observations'] += 1
                    run.save()
        assert data['core_admissions'] == data['exact_exports'] == data['reference_refusals'] == 6
        assert data['refused_grants'] == run.host['expected_wrong_or_missing_grants'] == 24
        assert data['native_observations'] == run.host['expected_native_observations'] == 252
        assert data['alias_observations'] == 60 and data['empty_null_observations'] == 12
        assert len(data['artifacts']) == 6 and len(data['cases']) == 30
        run.save()
    print('PASS: normal byte host;24 refused/6 exact grants;6 Reference foreign refusals;252 native+60 aliases+12 null-empty')


if __name__ == '__main__':
    main()
