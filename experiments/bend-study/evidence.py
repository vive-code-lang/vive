"""Validate the retained source observations without executing an upstream tool."""
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PIN = '9d514f3bb0d77524fcaa652645c902e4524eb838'
REFUSALS = {'duplicate_affine': 'consumed more than once',
            'nondecreasing': 'a decreasing self-call',
            'false_proof': '- expected : 0\n- observed : 1'}


def validate(data):
    assert data['status'] == 'passed' and data['upstream_revision'] == PIN
    assert re.fullmatch('[0-9a-f]{40}', data['vive_revision'])
    assert data['upstream_repository'] == 'https://github.com/bendlang/bend'
    assert not data['proof_kernel_executed'] and not data['official_bun_cli_executed'] and not data['gpu_executed']
    assert data['profiles'] == {
        'official-style-O3': ['-O3'],
        'size-Oz-gc': ['-Oz', '-ffunction-sections', '-fdata-sections', '-Wl,--gc-sections', '-s'],
    }
    assert (data['checked_cases'], data['checker_refusals'], data['native_runs'], data['js_runs']) == (8, 3, 10, 5)
    cases = json.loads((HERE / 'cases.json').read_text())['cases']
    receipts = {c['label']: c for c in data['commands']}
    assert len(receipts) == len(data['commands']) == 60
    assert all(r.get('outcome') != 'timeout' and r['diagnostic_seconds'] >= 0 for r in receipts.values())
    observations = {c['id']: c for c in data['cases']}
    assert len(observations) == len(data['cases']) == 8
    for case in cases:
        name = case['id']
        receipt = receipts[name + '-check-emit']
        assert receipt['argv'][0:2] == ['node', '$VIVE_ROOT/experiments/bend-study/probe.mjs']
        assert receipt['argv'][2] == '$BEND_ROOT' and not receipt['stderr']
        actual = json.loads(receipt['stdout'])
        assert actual == observations[name]['api_observation']
        if case['checker'] == 'reject':
            assert receipt['exit_code'] == 2 and actual['status'] == 'rejected-or-failed'
            assert REFUSALS[name] in actual['error'] and 'check_ms' not in actual['times']
            assert observations[name]['binaries'] == {}
            continue
        assert receipt['exit_code'] == 0 and actual['status'] == 'checked-and-emitted'
        assert actual['interpreter'] == case['interpreter'] and actual['c_bytes'] > 0 and actual['js_bytes'] > 0
        js = receipts[name + '-js']
        assert js['exit_code'] == case['native_exit']
        if case['native_exit']:
            assert 'runtime fail-stop' in js['stderr']
        else:
            assert js['stdout'] == case['native_stdout'] and not js['stderr']
        for profile, flags in data['profiles'].items():
            prefix = name + '-' + profile
            build, native = receipts[prefix + '-build'], receipts[prefix + '-run']
            assert build['exit_code'] == 0 and not build['stderr']
            assert build['argv'][:2] == ['clang-18', '-std=c11']
            assert build['argv'][2:2+len(flags)] == flags
            assert native['argv'] == [build['argv'][-1], '+RTS', '--threads', '1', '--gpu', 'off']
            assert native['exit_code'] == case['native_exit']
            assert native['stdout'] == case['native_stdout'] and native['stderr'] == case['native_stderr']
            binary = observations[name]['binaries'][profile]
            assert binary['bytes'] > 0
            for kind in ('sections', 'needed'):
                record = receipts[prefix + '-' + kind]
                assert record['exit_code'] == 0 and not record['stderr'] and record['stdout']
    assert data['same_generated_c_as_scalar'] == dict(unreachable_proof=True, erased_proof=True, affine_discard=False)
    assert data['unbalanced_runtime_limits_observed']
    for profile, count in data['output_only_c_control_bytes'].items():
        assert count > 0
        receipt = receipts[profile + '-c-control-run']
        assert receipt['exit_code'] == 0 and receipt['stdout'] == '42\n' and not receipt['stderr']
