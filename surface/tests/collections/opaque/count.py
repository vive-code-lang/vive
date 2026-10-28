#!/usr/bin/env python3
"""Count qualified vector programs with their actual library boundaries."""
import argparse
import importlib.util
import json
from pathlib import Path
import subprocess

import tiktoken

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
DIRECT = HERE.parent / 'direct'
VECTOR = HERE.parent / 'vector'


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
    common = load('direct_count', DIRECT / 'count.py')
    flat_check = load('instance_evidence', DIRECT / 'evidence.py')
    module_check = load('opaque_evidence', HERE / 'evidence.py')
    core_check = load('vector_evidence', VECTOR / 'evidence.py')
    paths = {name: ROOT / 'docs/spec/results' / filename for name, filename in (
        ('flat', 'surface-collection-instances-current.json'),
        ('module', 'surface-opaque-resource-modules.json'),
        ('core', 'surface-collection-core-current.json'))}
    flat = flat_check.expand(json.loads(paths['flat'].read_text()))['qualified']
    modular = module_check.expand(json.loads(paths['module'].read_text()))['vector']
    core = json.loads(paths['core'].read_text())
    for row in flat.values(): flat_check.validate(row)
    for row in modular.values(): module_check.validate_vector(row)
    core_pin = core['runs']['clang']['source_state_start']['commit']
    core_check.validate_core(core, source=core_pin,
        tools=core['runs']['clang']['core_tools_built_from'])
    pins = dict(surface_flat=flat['clang']['source_state_start']['commit'],
                surface_library=modular['clang']['source_state_start']['commit'],
                core_direct=core_pin, core_adapter=core_pin)
    assert flat['gcc']['source_state_start']['commit'] == pins['surface_flat']
    assert modular['gcc']['source_state_start']['commit'] == pins['surface_library']
    authored = dict(surface_flat={DIRECT / 'candidate.surface.vive'},
                    surface_library={HERE / 'application.vive', HERE / 'bag.vive'},
                    core_direct={VECTOR / 'core-direct.vive'},
                    core_adapter={VECTOR / 'core-adapter.vive', VECTOR / 'library.vive'})
    complete, builtins = {}, {}
    for arm, files in authored.items():
        roots = files | ({ROOT / 'core/std/owned_vector.vive'} if arm.startswith('surface') else set())
        complete[arm], builtins[arm] = set(), set()
        for path in roots:
            members, profiles = common.closure(path)
            complete[arm] |= members
            builtins[arm] |= profiles
        for path in complete[arm]:
            old = subprocess.check_output(['git', 'show', pins[arm]+':'+str(path.relative_to(ROOT))], cwd=ROOT)
            assert old == path.read_bytes(), ('changed since execution', arm, path)
    files = set().union(*complete.values())
    inputs = files | set(paths.values()) | {HERE / 'count.py', HERE / 'ACCOUNTING.md',
        HERE / 'evidence.py', DIRECT / 'count.py', DIRECT / 'evidence.py',
        DIRECT / 'holdouts.json', VECTOR / 'evidence.py', VECTOR / 'cases.json'}
    relative = sorted(str(p.relative_to(ROOT)) for p in inputs)
    common.git('ls-files', '--error-unmatch', '--', *relative)
    assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', *relative], cwd=ROOT).returncode == 0
    record = dict(status='counted-after-qualification', git_base=common.git('rev-parse', 'HEAD'),
        qualified_sources=pins, inputs=relative, tokenizer_version=tiktoken.__version__,
        authored_paths={k: sorted(str(p.relative_to(ROOT)) for p in v) for k, v in authored.items()},
        complete_paths={k: sorted(str(p.relative_to(ROOT)) for p in v) for k, v in complete.items()},
        builtin_profiles={k: sorted(v) for k, v in builtins.items()}, counts={},
        held_out=False, minimum_gate_established=False, whole_agent_cost='unmeasured',
        limitations=['One finite vector workload; no full public-API equivalence or native proof.',
            'Client bodies also differ; this is not an isolated module ablation.',
            'Complete closures count source files, not reachable binary code.',
            'Original native pins are preserved; counting does not rerun native execution.'])
    for name in ('cl100k_base', 'o200k_base'):
        encoder = tiktoken.get_encoding(name)
        per_file = {str(p.relative_to(ROOT)): len(encoder.encode(p.read_text(), disallowed_special=())) for p in sorted(files)}
        result = dict(files=per_file)
        for boundary, groups in [('authored', authored), ('complete', complete)]:
            totals = {arm: sum(per_file[str(p.relative_to(ROOT))] for p in members) for arm, members in groups.items()}
            best = min(('core_direct', 'core_adapter'), key=totals.get)
            result[boundary] = dict(tokens=totals, strongest_core=best,
                surface_core_ratios={arm: totals[arm] / totals[best] for arm in ('surface_flat', 'surface_library')})
        record['counts'][name] = result
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps({k: {b: v[b] for b in ('authored', 'complete')} for k, v in record['counts'].items()}, indent=2))


if __name__ == '__main__':
    main()
