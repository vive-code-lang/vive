#!/usr/bin/env python3
"""Count qualified one/two/three-client source projects and cold closures."""
import argparse
import importlib.util
import json
from pathlib import Path
import subprocess

import tiktoken

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    common = load('resource_count_common', HERE.parents[1] / 'direct/count.py')
    evidence = load('resource_reuse_evidence', HERE / 'evidence.py')
    report_paths = [ROOT / 'docs/spec/results' / name for name in (
        'surface-resource-reuse.json', 'surface-resource-reuse-core.json')]
    surface, core = [evidence.expand(json.loads(p.read_text())) for p in report_paths]
    evidence.validate(surface)
    evidence.validate(core)
    names = ('application', 'probe', 'larger_roundtrip')
    sources = dict(surface_flat=[HERE / 'single' / (name+'.vive') for name in names],
                   surface_shared=[HERE / 'shared' / (name+'.vive') for name in names],
                   core_direct=[HERE.parents[1] / 'vector/core-direct.vive',
                                HERE / 'core/probe.vive', HERE / 'core/larger_roundtrip.vive'])
    bag = HERE / 'shared/bag.vive'
    provider, builtins = common.closure(ROOT / 'core/std/owned_vector.vive')
    pins = dict(surface_flat=surface['source_start'], surface_shared=surface['source_start'],
                core_direct=core['source_start'])
    for arm, paths in sources.items():
        for path in set(paths) | provider | ({bag} if arm == 'surface_shared' else set()):
            old = subprocess.check_output(['git', 'show', pins[arm]+':'+str(path.relative_to(ROOT))], cwd=ROOT)
            assert old == path.read_bytes(), ('changed after execution', arm, path)
    files = set().union(*map(set, sources.values()), provider, {bag})
    inputs = files | set(report_paths) | {HERE / 'count.py', HERE / 'evidence.py',
        HERE / 'replay.py', HERE / 'PROTOCOL.md', HERE / 'probe-cases.json',
        HERE.parent / 'peer/fixture/cases.json', HERE.parents[1] / 'vector/cases.json',
        HERE.parents[1] / 'direct/count.py'}
    relative = sorted(str(p.relative_to(ROOT)) for p in inputs)
    common.git('ls-files', '--error-unmatch', '--', *relative)
    assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', *relative], cwd=ROOT).returncode == 0
    result = dict(status='counted-after-qualification', counting_revision=common.git('rev-parse', 'HEAD'),
        qualification_revisions=pins, inputs=relative, tokenizer_version=tiktoken.__version__,
        client_order=list(names), builtin_profiles=sorted(builtins), counts={},
        minimum_gate_established=False, whole_agent_cost='unmeasured', held_out=False,
        limits=['Visible source comparison; direct Core implements finite behavior, not an opaque public Surface API.',
               'Whole-file provider closures are not compiled/reachable binary size.',
               'Common observers, teaching, tools, failed authoring and repair tokens are excluded from source counts.',
               'Core controls are locally authored and qualified, not model-generated or externally optimized.'])
    for name in ('cl100k_base', 'o200k_base'):
        encoder = tiktoken.get_encoding(name)
        counts = {str(p.relative_to(ROOT)): len(encoder.encode(p.read_text(), disallowed_special=())) for p in sorted(files)}
        def cost(paths): return sum(counts[str(p.relative_to(ROOT))] for p in paths)
        rows = []
        for size in (1, 2, 3):
            arms = {}
            for arm, paths in sources.items():
                library = {bag} if arm == 'surface_shared' else set()
                authored = set(paths[:size]) | library
                closure = authored | provider
                arms[arm] = dict(authored_tokens=cost(authored), complete_tokens=cost(closure),
                    authored_paths=sorted(str(p.relative_to(ROOT)) for p in authored),
                    complete_paths=sorted(str(p.relative_to(ROOT)) for p in closure),
                    per_client_cold_authored=[cost({p} | library) for p in paths[:size]],
                    per_client_cold_complete=[cost({p} | library | provider) for p in paths[:size]])
                arms[arm]['uncached_cold_complete_total'] = sum(arms[arm]['per_client_cold_complete'])
            rows.append(dict(clients=size, arms=arms,
                authored_ratios_to_core={arm: arms[arm]['authored_tokens'] / arms['core_direct']['authored_tokens']
                                        for arm in ('surface_flat', 'surface_shared')},
                complete_ratios_to_core={arm: arms[arm]['complete_tokens'] / arms['core_direct']['complete_tokens']
                                        for arm in ('surface_flat', 'surface_shared')}))
        result['counts'][name] = dict(files=counts, projects=rows)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    for name, counts in result['counts'].items():
        print(name)
        for row in counts['projects']:
            print(row['clients'], {arm: data['authored_tokens'] for arm, data in row['arms'].items()},
                  'ratios', row['authored_ratios_to_core'])


if __name__ == '__main__':
    main()
