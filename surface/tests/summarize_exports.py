#!/usr/bin/env python3
"""Publish portable evidence from two retained exports.py runs; never invent passes."""
import argparse
import json
from pathlib import Path

SENTINEL = 0xDEADBEEFF00DFADE


def normalize(status, value, wanted):
    if not status:
        return {'status': 'trap'}
    assert type(value) is int
    if type(wanted.get('value')) is bool:
        assert value in (0, 1)
        value = bool(value)
    return {'status': 'ok', 'value': value}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--clang', type=Path, required=True)
    parser.add_argument('--gcc', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    result = {'schema_version': 1, 'profile': 'scalar-0-direct-word',
              'status': 'passed', 'passed': True, 'cases': [], 'toolchains': {}, 'executions': {}}
    cases = None
    reports = {}
    for compiler, path in [('clang', args.clang), ('gcc', args.gcc)]:
        record = json.loads((path / 'results.json').read_text())
        assert record['status'] == 'passed' and not record['runtime_object_linked']
        assert all(command['exit'] == 0 for command in record['commands'])
        current = json.loads((path / 'cases.json').read_text())
        assert current and (cases is None or current == cases)
        cases = current
        assert len({case['id'] for case in cases}) == len(cases)
        assert record['reference_calls'] == record['rust_calls'] == len(cases)
        reference = {item['id']: item['result'] for item in record['references']}
        native = {item['id']: item for item in record['rust_results']}
        assert len(reference) == len(native) == len(cases)
        reports[compiler] = (reference, native)
        c_version = (path / 'logs/cc-version.stdout').read_text().splitlines()[0]
        assert compiler in c_version.lower()
        result['toolchains'][compiler] = {'c': c_version,
            'rust': (path / 'logs/rustc-version.stdout').read_text().splitlines()[0]}
        result['toolchains'][compiler]['optimization'] = record.get('native_optimization', '-O2')
        result.setdefault('call_strategy', record.get('call_strategy', 'inline'))
        assert result['call_strategy'] == record.get('call_strategy', 'inline')
        result['executions'][compiler] = {'reference_calls': len(cases), 'rust_calls': len(cases),
            'commands': len(record['commands']), 'all_commands_succeeded': True}
        result.setdefault('git_base', record['source_repository']['git_head'])
        assert result['git_base'] == record['source_repository']['git_head']
        # Older runs recorded the frontend entry points in this summarizer.
        legacy_sources = ['surface/compiler/frontend.py', 'surface/compiler/cli.py']
        if result['call_strategy'] == 'shared':
            legacy_sources.append('surface/compiler/shared.py')
        sources = [*record.get('compiler_sources', legacy_sources), 'surface/vive',
                   record.get('runner_source', 'surface/tests/exports.py')]
        result.setdefault('source_paths', sources)
        assert result['source_paths'] == sources
    for case in cases:
        outcomes = {}
        for compiler, (reference, native) in reports.items():
            ref, run = reference[case['id']], native[case['id']]
            assert ref['status'] in ('ok', 'err') and type(run['ok']) is bool
            assert ref['status'] != 'err' or ref['result'] is None
            assert run['ok'] or run['result'] == SENTINEL, 'native result changed on trap'
            outcomes['reference-'+compiler] = normalize(ref['status']=='ok', ref['result'], case['expected'])
            outcomes['native-'+compiler] = normalize(run['ok'], run['result'], case['expected'])
        assert all(value == case['expected'] for value in outcomes.values()), case['id']
        result['cases'].append({**case, 'outcomes': outcomes})
    result.update(expected_cases=len(cases), exports=sorted({case['entry'] for case in cases}),
        source_paths=result['source_paths'] + ['surface/tests/summarize_exports.py', 'surface/tests/oracles.py',
            'surface/tests/programs/scalars.vive', 'surface/tests/programs/export_zero.vive',
            'surface/spec/examples/sum.vive'],
        controls={'zero_argument_success': 3, 'zero_argument_trap': 'false; result unchanged',
                  'trap_result_sentinel': SENTINEL, 'runtime_object_linked': False},
        limitations=['Finite independent scalar corpus, not a general compiler proof.',
            'Caller supplies a valid aligned writable result pointer; richer host/resource/traversal interfaces remain open.',
            'No deployment-size, performance or whole-agent cost claim.',
            'Git base alone does not certify uncommitted source; retain raw runs and publish with the implementation checkpoint.'])
    args.report.parent.mkdir(parents=True, exist_ok=True)
    temporary = args.report.with_suffix('.json.tmp')
    temporary.write_text(json.dumps(result, indent=2)+'\n'); temporary.replace(args.report)
    print(f'Published evidence for {len(cases)} inputs across both compiler/reference/Rust runs')


if __name__ == '__main__':
    main()
