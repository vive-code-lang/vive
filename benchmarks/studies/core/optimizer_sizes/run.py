"""Rebuild checked Linux collection and loop-version products and measure their exact ELF extents."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.optimizer_sizes.prepare import AFTER, BEFORE, compiler, source_view, tool_directory

PANELS = json.loads((HERE / 'panels.json').read_text())
ROLES = ('baseline', 'candidate', 'cpp', 'rust', 'before', 'after')
CASES = ('vector', 'deque', 'map', 'vector_reserved', 'map_reserved')


def compare(original, fresh):
    return {key: {'original_bytes': original[key], 'fresh_bytes': value, 'delta_bytes': value - original[key]}
            for key, value in fresh.items() if key in original}


def observe(panel, role, args, output, env):
    original = panel['source_revision']
    driver = {'before': BEFORE, 'after': AFTER}.get(role, original)
    control_runtime = panel['baseline'] if panel['family'] == 'collections' else panel['candidate']
    revision = {'before': BEFORE, 'after': AFTER, 'baseline': panel['baseline'],
                'candidate': panel['candidate'], 'cpp': control_runtime, 'rust': control_runtime}[role]
    supplied = {'before': args.before_core, 'after': args.core}.get(role)
    core = compiler(args.repo, args.issuer_cache, revision, supplied)
    view = source_view(args.repo, args.cache, panel, driver)
    actor_dir = output / panel['id']
    argv = [sys.executable, HERE / 'actor.py', panel['family'], view, role, core, actor_dir,
            '--workload', panel['workload'], '--comparison', panel['comparison'], '--frame-control', args.frame_control]
    if args.full:
        argv.append('--full')
    for case in args.case or []:
        argv.extend(['--case', case])
    subprocess.run(argv, env=env, check=True)
    observation = json.loads((actor_dir / (role + '.json')).read_text())
    return panel['id'], role, dict(driver_revision=driver, runtime_revision=revision, **observation)


def run(args, output):
    output.mkdir(parents=True, exist_ok=True)
    tools = tool_directory(output, args.clang, args.clangxx, args.rustc)
    env = dict(os.environ, PATH=str(tools) + os.pathsep + os.environ['PATH'], CC=str(tools / 'clang'),
               PYTHONDONTWRITEBYTECODE='1')
    versions = {tool: subprocess.check_output([tool, '--version'], env=env, text=True).splitlines()[0]
                for tool in ('clang', 'clang++', 'rustc', 'ld', 'nm', 'size')}
    panels = [panel for panel in PANELS if panel['family'] == args.family]
    if args.panel:
        selected = set(args.panel)
        panels = [panel for panel in panels if panel['id'] in selected]
        if len(panels) != len(selected):
            raise SystemExit('Choose a panel belonging to this study.')
    elif not args.full:
        panels = panels[:1]
    roles = args.role or ROLES
    if args.frame_control != 'stock' and (
            any(p['workload'] != 'frame' for p in panels) or any(r not in ('before', 'after') for r in roles)):
        raise SystemExit('Choose a copied-frame panel and the before/after Core roles for a frame control.')
    results = {p['id']: {'input': p, 'actors': {}, 'historical_comparison': {}} for p in panels}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        tasks = [pool.submit(observe, p, role, args, output, env) for p in panels for role in roles]
        for task in tasks:
            key, role, observation = task.result()
            results[key]['actors'][role] = observation
    comparisons = []
    for panel in panels:
        result = results[panel['id']]
        receipt = json.loads(subprocess.check_output(
            ['git', '-C', args.repo, 'show', panel['source_revision'] + ':' + panel['receipt']], text=True))
        for role in ('baseline', 'candidate', 'cpp', 'rust'):
            if role not in result['actors']:
                continue
            actor = result['actors'][role]
            if args.family == 'collections':
                fields = compare(receipt['linked_text_bytes'][role], actor['linked_text_bytes'])
                partial = receipt['vive_application_text_bytes'].get(role, {})
                if partial:
                    actor['historical_application_object_comparison'] = compare(partial, actor['application_object_text_bytes'])
            else:
                fields = compare(receipt['codegen'][role]['symbol_bytes'], actor['symbol_bytes'])
                missing = receipt['codegen'][role]['symbol_bytes'].keys() - actor['symbol_bytes'].keys()
                if missing:
                    raise ValueError(f'{panel["id"]}/{role} lacks linked symbols {sorted(missing)}')
            result['historical_comparison'][role] = fields
            comparisons.extend(fields.values())
    return dict(study='core-collection-linked-text' if args.family == 'collections' else 'core-loop-version-symbols',
                platform=platform.platform(), tools=versions, frame_control=args.frame_control, original_field_count=len(comparisons),
                byte_identical_original_fields=sum(row['delta_bytes'] == 0 for row in comparisons),
                panels=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=['collections', 'loop-version'])
    parser.add_argument('--repo', type=Path, default=ROOT, help='Git checkout containing the public historical revisions')
    parser.add_argument('--cache', type=Path, default=Path(tempfile.gettempdir()) / 'vive-optimizer-sizes')
    parser.add_argument('--issuer-cache', type=Path, help='shared cache with issuers/<revision>/core')
    parser.add_argument('--core', type=Path, help='prepared c6014b6e7 Core')
    parser.add_argument('--before-core', type=Path, help='prepared b5df8260c Core')
    parser.add_argument('--clang', default=os.getenv('CC') or shutil.which('clang-18') or 'clang')
    parser.add_argument('--clangxx', default=os.getenv('CXX') or shutil.which('clang++-18') or 'clang++')
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--role', action='append', choices=ROLES, help='restrict to one or more product providers')
    parser.add_argument('--panel', action='append', choices=[p['id'] for p in PANELS])
    parser.add_argument('--case', action='append', choices=CASES, help='select a collection application')
    parser.add_argument('--frame-control', choices=['stock', 'scalar', 'no-inline', 'checked-loop'], default='stock')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--full', action='store_true', help='all original sizes and large collection checks')
    parser.add_argument('--check-only', action='store_true', help='use the default bounded physical check')
    parser.add_argument('--artifacts', type=Path, help='retain programs, disassembly and per-provider observations')
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    args.repo = args.repo.resolve()
    args.cache = args.cache.resolve()
    args.issuer_cache = (args.issuer_cache or args.cache).resolve()
    if args.case and args.family != 'collections':
        parser.error('--case selects a collection application')
    with tempfile.TemporaryDirectory() as temp:
        result = run(args, args.artifacts.resolve() if args.artifacts else Path(temp))
    body = json.dumps(result, indent=2) + '\n'
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(body)
        print(f"{result['study']}: {result['byte_identical_original_fields']}/{result['original_field_count']} original extents match")
    else:
        print(body, end='')


if __name__ == '__main__':
    main()
