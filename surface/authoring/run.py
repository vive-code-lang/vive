#!/usr/bin/env python3
"""Compare declared scalar sources only after independent full-flow validation."""
import argparse
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import time

from oracles import expected, inputs, KNOWN

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
SENTINEL = 0xDEADBEEFF00DFADE


def driver(arity):
    parameters = ', '.join(['uint64_t'] * arity + ['uint64_t *'])
    arguments = ', '.join([f'strtoull(argv[{i+1}], NULL, 10)' for i in range(arity)] + ['&value'])
    return f'''#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_pilot({parameters});
int main(int argc, char **argv) {{
    if (argc != {arity+1}) return 2;
    uint64_t value = UINT64_C({SENTINEL});
    bool ok = vive_pilot({arguments});
    if (!ok && value != UINT64_C({SENTINEL})) return 3;
    if (ok) printf("{{\\\"status\\\":\\\"ok\\\",\\\"value\\\":%" PRIu64 "}}\\n", value);
    else puts("{{\\\"status\\\":\\\"trap\\\"}}");
    return 0;
}}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--cc', default=os.environ.get('CC', shutil.which('cc')))
    args = parser.parse_args()
    report = {'schema_version': 1, 'status': 'running', 'passed': False,
              'study': 'scalar-source-pilot-1', 'tasks': [], 'whole_agent_cost': 'unmeasured'}
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save():
        temp = args.report.with_suffix('.json.tmp')
        temp.write_text(json.dumps(report, indent=2) + '\n'); temp.replace(args.report)

    def run(label, argv):
        result = subprocess.run([str(x) for x in argv], cwd=ROOT, capture_output=True,
                                text=True, timeout=120)
        (logs / (label + '.stdout')).write_text(result.stdout)
        (logs / (label + '.stderr')).write_text(result.stderr)
        if result.returncode:
            raise RuntimeError(f'{label}: exit {result.returncode}: {result.stderr[-1500:]}')
        return result.stdout

    save()
    try:
        import tiktoken
        assert tiktoken.__version__ == '0.12.0', 'install the pinned authoring requirements'
        out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
        logs = out / 'logs'; logs.mkdir()
        cc = shutil.which(args.cc) if args.cc else None
        if not cc:
            raise RuntimeError('system C compiler required; no skipped stage can pass')
        native = ROOT / 'core/.lake/build/bin/nativeC'
        if not native.is_file():
            raise RuntimeError('build the pinned Core nativeC executable first')
        protocol = json.loads((HERE / 'tasks.json').read_text())
        assert len(protocol['tasks']) == 6
        for task, values, answer in KNOWN:
            assert expected(task, values) == answer, (task, values)
        tokenizers = {name: tiktoken.get_encoding(name) for name in protocol['tokenizers']}
        report.update(git_base=run('git-base', ['git', 'rev-parse', 'HEAD']).strip(),
            task_protocol_commit=run('protocol-commit', ['git', 'log', '-1', '--format=%H', '--', 'surface/authoring/tasks.json']).strip(),
            pending_paths=run('worktree', ['git', 'status', '--short', '--', 'surface/']).splitlines(),
            toolchains={'c': run('cc-version', [cc, '--version']).splitlines()[0],
                        'tiktoken': tiktoken.__version__, 'python': sys.version.split()[0]},
            method='Complete-source engineering probe by one implementer; not blind authoring or a held-out success study',
            source_paths=['surface/authoring/tasks.json', 'surface/authoring/oracles.py', 'surface/authoring/run.py'])
        for task in protocol['tasks']:
            name, arity = task['id'], task['arity']
            report['stage'] = name; save()
            directory = out / name; directory.mkdir()
            caller = directory / 'caller.c'; caller.write_text(driver(arity))
            sources = {side: HERE / side / (name + '.vive') for side in ('surface', 'core')}
            lowered = directory / 'surface.vive'
            run(name+'-surface-emit', [sys.executable, ROOT / 'surface/vive', 'emit-core-export',
                sources['surface'], '--entry', 'solve', '--output', lowered, '--map', directory / 'surface.map.json'])
            programs = {'surface': (lowered, 'surface_export'), 'core': (sources['core'], 'solve')}
            binaries, sizes, times = {}, {}, {}
            for side, (program, entry) in programs.items():
                label = name + '-' + side
                c = directory / (side + '.c')
                # Public export performs actual Core parsing, type checking and admission.
                c.write_text(run(label+'-export', [native, 'export', program, entry, 'vive_pilot']))
                for opt in ('0', '2'):
                    binary = directory / (side + '-O' + opt)
                    started = time.monotonic()
                    run(label+'-compile-O'+opt, [cc, '-std=c11', '-O'+opt, '-I', ROOT / 'core/runtime', c, caller, '-o', binary])
                    binaries[side+'-O'+opt] = binary
                    sizes[side+'-O'+opt] = binary.stat().st_size
                    times[side+'-O'+opt] = round(time.monotonic()-started, 6)
            cases = []
            for index, values in enumerate(inputs(name)):
                wanted, outcomes = expected(name, values), {}
                label = name + '-' + str(index)
                for side, (program, entry) in programs.items():
                    raw = json.loads(run(label+'-reference-'+side, [native, 'reference', program, entry, *values]))
                    assert set(raw) == {'status', 'result'} and raw['status'] in ('ok', 'err'), raw
                    assert raw['status'] != 'err' or raw['result'] is None, raw
                    outcomes['reference-'+side] = ({'status': 'trap'} if raw['status'] == 'err'
                        else {'status': 'ok', 'value': raw['result']})
                for profile, binary in binaries.items():
                    outcomes[profile] = json.loads(run(label+'-'+profile, [binary, *values]))
                assert all(value == wanted for value in outcomes.values()), (name, values, wanted, outcomes)
                cases.append({'inputs': list(values), 'expected': wanted, 'outcomes': outcomes})
            counts = {encoding: {side: len(tokenizer.encode(path.read_text(), disallowed_special=()))
                for side, path in sources.items()} for encoding, tokenizer in tokenizers.items()}
            report['tasks'].append({'id': name, 'status': 'passed', 'source_tokens': counts,
                'ratios': {key: value['surface']/value['core'] for key, value in counts.items()},
                'sources': {side: path.relative_to(ROOT).as_posix() for side, path in sources.items()},
                'cases': cases, 'native_driver_bytes': sizes, 'native_compile_seconds': times})
            save(); print(f'{name}: {len(cases)} cases pass both references and four native paths', flush=True)
        summaries = {}
        for encoding in tokenizers:
            ratios = [task['ratios'][encoding] for task in report['tasks']]
            summaries[encoding] = {'median_surface_core_ratio': statistics.median(ratios),
                'source_2x_floor_met_on_this_development_set': statistics.median(ratios) <= 0.5,
                'total_tokens': {side: sum(t['source_tokens'][encoding][side] for t in report['tasks'])
                                 for side in ('surface', 'core')}}
        api_source = ROOT / 'surface/tests/programs/scalars.vive'
        full_api = run('full-api', [sys.executable, ROOT / 'surface/vive', 'api', api_source])
        selected_api = run('selected-api', [sys.executable, ROOT / 'surface/vive', 'api', api_source,
                                         '--entry', 'inferred_compose'])
        selected = json.loads(selected_api)
        assert selected['domains'] == {'Tiny': [0, 10]}
        assert selected['functions'] == {'inferred_compose': {'parameters': [['n', 'Tiny']], 'result': 'Tiny'}}
        report['api_retrieval'] = {'source': api_source.relative_to(ROOT).as_posix(),
            'selected_entry': 'inferred_compose', 'complete_export_count': len(json.loads(full_api)['functions']),
            'output_tokens': {encoding: {'all_exports': len(tokenizer.encode(full_api)),
                                         'selected_export': len(tokenizer.encode(selected_api))}
                              for encoding, tokenizer in tokenizers.items()},
            'scope': 'Exact CLI output counts only; not a model run or a direct-Core baseline. Request/tool envelopes and cache state are excluded.'}
        report.update(status='passed', passed=True, stage='complete', summaries=summaries,
            cases=sum(len(task['cases']) for task in report['tasks']),
            limitations=['Finite closed scalar programs; no full language, resource or concurrency coverage.',
                'Single implementer and published expectations; no blind authoring, repeated models or held-out success claims.',
                'Source counts only; prompts, context, tools, repairs, failures and whole-agent costs remain unmeasured.',
                'Native sizes include the observation driver; not production deployment comparisons.',
                'Git base identifies the starting revision; pending paths describe uncommitted work, not a source attestation.'])
        save(); print(json.dumps(summaries, indent=2)); return 0
    except Exception as error:
        report.update(status='failed', passed=False, error=str(error)); save()
        print(f'FAIL: {error}', file=sys.stderr); return 1


if __name__ == '__main__':
    raise SystemExit(main())
