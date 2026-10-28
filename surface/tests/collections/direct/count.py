#!/usr/bin/env python3
"""Count execution-qualified direct-instance and handwritten Core source closures."""
import argparse
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

# The older direct Core probe is named inspect.py. Keep it off the import path
# so tokenizer dependencies receive Python's standard inspect module.
sys.path = [p for p in sys.path if Path(p).resolve() != Path(__file__).resolve().parent]
import tiktoken

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
VECTOR = HERE.parent/'vector'


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()


def closure(path):
    seen, builtins = set(), set()
    def visit(current):
        current = current.resolve()
        if current in seen: return
        assert current.is_file() and current.is_relative_to(ROOT)
        seen.add(current)
        for name in re.findall(r'(?m)^import ([^\s#]+)\s*$', current.read_text()):
            if name == 'storage': builtins.add(name)
            else: visit(current.parent/name)
    visit(path)
    return seen, builtins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    instance_evidence = load('instance_evidence', HERE/'evidence.py')
    vector_evidence = load('vector_evidence', VECTOR/'evidence.py')
    surface_file = ROOT/'docs/spec/results/surface-collection-instances-current.json'
    core_file = ROOT/'docs/spec/results/surface-collection-core-current.json'
    surface = instance_evidence.expand(json.loads(surface_file.read_text()))['qualified']
    assert set(surface) == {'clang', 'gcc'}
    for report in surface.values(): instance_evidence.validate(report)
    core = json.loads(core_file.read_text())
    core_source = core['runs']['clang']['source_state_start']['commit']
    core_tools = core['runs']['clang']['core_tools_built_from']
    vector_evidence.validate_core(core, source=core_source, tools=core_tools)
    surface_source = surface['clang']['source_state_start']['commit']
    assert surface['gcc']['source_state_start']['commit'] == surface_source
    pins = dict(surface=surface_source, core_direct=core_source, core_adapter=core_source)
    authored = dict(surface={HERE/'candidate.surface.vive'}, core_direct={VECTOR/'core-direct.vive'},
                    core_adapter={VECTOR/'core-adapter.vive', VECTOR/'library.vive'})
    complete, builtins = {}, {}
    for arm, files in authored.items():
        roots = files | ({ROOT/'core/std/owned_vector.vive'} if arm=='surface' else set())
        complete[arm], builtins[arm] = set(), set()
        for file in roots:
            paths, profiles = closure(file); complete[arm] |= paths; builtins[arm] |= profiles
        for file in complete[arm]:
            prior = subprocess.check_output(['git', 'show', pins[arm]+':'+str(file.relative_to(ROOT))], cwd=ROOT)
            assert prior == file.read_bytes(), ('changed since qualification', arm, file)
    files = set().union(*complete.values())
    inputs = files | {surface_file, core_file, HERE/'count.py', HERE/'ACCOUNTING.md', HERE/'evidence.py',
                      VECTOR/'count.py', VECTOR/'evidence.py', VECTOR/'cases.json'}
    paths = sorted(str(file.relative_to(ROOT)) for file in inputs)
    git('ls-files', '--error-unmatch', '--', *paths)
    assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', *paths], cwd=ROOT).returncode == 0
    report = dict(status='counted-after-qualification', git_base=git('rev-parse', 'HEAD'),
        qualified_sources=pins, tokenizer_version=tiktoken.__version__, inputs=paths,
        authored_paths={k: sorted(str(p.relative_to(ROOT)) for p in v) for k,v in authored.items()},
        complete_paths={k: sorted(str(p.relative_to(ROOT)) for p in v) for k,v in complete.items()},
        builtin_profiles={k: sorted(v) for k,v in builtins.items()},
        surface_provider_argument='--core-library core/std/owned_vector.vive', counts={},
        held_out=False, minimum_gate_established=False, whole_agent_cost='unmeasured', binary_size='unmeasured')
    for encoding in ('cl100k_base', 'o200k_base'):
        tokenizer = tiktoken.get_encoding(encoding)
        per_file = {str(file.relative_to(ROOT)): len(tokenizer.encode(file.read_text(), disallowed_special=())) for file in sorted(files)}
        result = dict(files=per_file)
        for boundary, groups in [('authored', authored), ('complete', complete)]:
            totals = {arm: sum(per_file[str(file.relative_to(ROOT))] for file in members) for arm,members in groups.items()}
            best = min(('core_direct', 'core_adapter'), key=totals.get)
            result[boundary] = dict(tokens=totals, strongest_core=best, surface_core_ratio=totals['surface']/totals[best],
                                    core_surface_efficiency=totals[best]/totals['surface'])
        report['counts'][encoding] = result
    report['limitations'] = ['One visible development workload, not held-out or whole-agent acceptance.',
        'Complete closure counts whole imported files, not reachable machine code.',
        'Native observers and compiler/teaching/retrieval costs are excluded equally from source counts, not declared free.',
        'Removing a handwritten adapter does not establish a minimum efficiency, runtime or binary-size win.']
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: {b: v[b] for b in ('authored', 'complete')} for k,v in report['counts'].items()}, indent=2))


if __name__ == '__main__': main()
