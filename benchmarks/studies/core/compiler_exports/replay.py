#!/usr/bin/env python3
"""Measure ordinary Core compiler processes on recovered source graphs and public ports."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import filecmp
from fnmatch import fnmatchcase
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.compiler_exports.sources import issuer_revision, materialize, requests
from benchmarks.studies.core.compiler_exports.closures import census
FAST = {'clang-copies': ('utf8',), 'ordinary-bindings': ('existing-policy', 'wide-explicit', 'wide-ordinary'),
        'contextual-calls': ('calls-2', 'calls-32', 'encode'), 'label-conditions': ('fields', 'plain'),
        'resource-equations': ('node-word', 'node-settle', 'node-ticket'), 'foreign-worker': ('wv-open', 'wv-block'), 'reference-memory': ('stack', 'g711'),
        'foreign-parameters': ('read',), 'foreign-slots': ('read',), 'worker-functions': ('encode',)}
SAME_ARGV = {'foreign-parameters', 'foreign-slots', 'worker-functions'}
COUNTERS = {'clang-copies', 'label-conditions', 'resource-equations', 'foreign-worker', 'reference-memory'} | SAME_ARGV
PARALLEL_PROFILES = {'label-conditions', 'resource-equations', 'foreign-worker'}


def execute(argv, env, stdout, stderr, status, *, cwd=None):
    with stdout.open('wb') as output, stderr.open('wb') as error:
        start = time.perf_counter_ns()
        child = subprocess.Popen(argv, cwd=cwd, env=env, stdout=output, stderr=error)
        _, ended, usage = os.wait4(child.pid, 0)
        elapsed = time.perf_counter_ns() - start
        child.returncode = os.waitstatus_to_exitcode(ended)
    if child.returncode != status:
        raise RuntimeError(f'{argv} returned {child.returncode}, expected {status}: {stderr.read_text()[-1600:]}')
    return dict(wall_ns=elapsed, child_user_ns=round(usage.ru_utime * 1e9), child_system_ns=round(usage.ru_stime * 1e9))


def observe_ir(profile, labels=False, *, predicates=None):
    total = None
    symbols, edges = {}, defaultdict(lambda: [0, 0])
    matcher = re.compile(r'^(c?fn)=\((\d+)\)(?: (.+))?$')
    caller = callee = pending = None
    with profile.open() as stream:
        for line in stream:
            if line.startswith('events: ') and line.split()[1:] != ['Ir']:
                raise ValueError(f'{profile}: expected Callgrind Ir')
            if line.startswith('summary: '):
                total = int(line.split()[1])
            if not (labels or predicates):
                continue
            m = matcher.match(line.rstrip())
            if m:
                category, index, name = m.groups()
                if name:
                    symbols[index] = name
                if category == 'fn':
                    caller = index
                else:
                    callee = index
                pending = None
            elif line.startswith('calls='):
                pending = int(line.split()[0].split('=')[1])
            elif pending and line[0] in '0123456789*+-':
                pair = edges[caller, callee]; pair[0] += pending; pair[1] += int(line.split()[1]); pending = None
    if total is None:
        raise ValueError(f'no completed Callgrind summary in {profile}')
    result = {'guest_instructions': total}
    if labels and predicates is None:
        predicates = {'label_string_hash': lambda a,b: ('_Statement_collect' in a or '_Statement_targets' in a) and b == 'lean_string_hash',
                      'target_fold': lambda a,b: a.endswith('_Statement_renderLines') and '_Statement_targets' in b,
                      'render': lambda a,b: b.endswith('_Statement_renderLines')}
    for name, include in (predicates or {}).items():
        matches = [v for (a,b),v in edges.items() if include(symbols[a], symbols[b])]
        result[name] = dict(calls=sum(v[0] for v in matches), inclusive_ir=sum(v[1] for v in matches))
    return result


def arguments(core, spec, source, tree, out):
    command = [core / '.lake/build/bin/nativeC']
    if spec.many:
        units = out / 'units'; units.mkdir(exist_ok=True)
        command += ['export-many', source, units, *[x for n in spec.many for x in (n, 'vive_' + n)]]
        emitted = [units / ('vive_' + n + '.c') for n in spec.many]
    elif spec.local:
        command += ['export-local', source, *[arg for name in spec.local for arg in (name, 'vive_' + name)]]
        emitted = [out / 'stdout.c']
    else:
        command += ['export', source, spec.procedure, spec.symbol or 'vive_' + spec.procedure]
        emitted = [out / 'stdout.c'] if not spec.status else []
    for path in spec.trusted:
        command += ['--trust-foreign-module', tree / path]
    return command, emitted


def select_paths(links):
    for alias, target in links:
        alias.unlink(missing_ok=True)
        alias.symlink_to(target, target_is_directory=True)


def run(args, out):
    arms = {name: core.resolve() for name, core in [('before', args.before_core), ('after', args.core)] if core}
    arms.update({a: Path(p).resolve() for a, p in (s.split('=', 1) for s in args.issuer)})
    selected = [s for s in requests(args.study) if (any(fnmatchcase(s.name, pattern) for pattern in args.case)
                if args.case else args.full or s.name in FAST[args.study])]
    if not selected:
        raise ValueError('no selected compiler inputs')
    inputs, bindings, raw, footprints, counts, pairs = {}, {}, [], [], [], []
    for name, core in arms.items():
        old = 'import storage' in (core / 'std/bit_reader_le.vive').read_text().splitlines()
        for spec in selected:
            if spec.name == 'wide-ordinary' and name == 'stock':
                continue
            dest = out / name / spec.name; dest.mkdir(parents=True)
            tree = dest / 'source'
            command_core, command_tree, command_out = core, tree, dest
            links = []
            if args.study in SAME_ARGV:
                # The original reader used one argv and the same input paths for both issuers.
                tree = out / 'inputs' / spec.name / ('storage' if old else 'checked')
                command_out = out / 'active' / spec.name
                command_out.mkdir(parents=True, exist_ok=True)
                command_core, command_tree = command_out / 'core', command_out / 'source'
                links = [(command_core, core), (command_tree, tree)]
                if spec.many:
                    (dest / 'units').mkdir()
                    links.append((command_out / 'units', dest / 'units'))
            materialize(args.repo, tree, spec, old)
            select_paths(links)
            bindings[name, spec.name] = links
            argv, emitted = arguments(command_core, spec, command_tree / spec.source, command_tree, command_out)
            units = [dest / u.relative_to(command_out) for u in emitted]
            env = dict(os.environ, VIVE_STDLIB=str(command_core / 'std'), LEAN_NUM_THREADS='1')
            stdout, stderr = dest / 'stdout.c', dest / 'stderr.txt'
            execute(argv, env, stdout, stderr, spec.status)
            if spec.name == 'node-ticket' and "'Node<Ticket>' has no implicit disposer" not in stderr.read_text():
                raise ValueError(f'{name}: the ticket failed for a different reason')
            inputs[name,spec.name] = (argv, env, stdout, stderr, units, dest)
    blocks = 0 if args.check_only else args.samples
    for block in range(blocks):
        for i,spec in enumerate(selected):
            names = [n for n in arms if (n,spec.name) in inputs]
            random.Random(args.seed + len(selected)*block + i).shuffle(names)
            for position,name in enumerate(names):
                argv, env, stdout, stderr, units, dest = inputs[name,spec.name]
                select_paths(bindings[name,spec.name])
                obs = execute(argv, env, stdout, stderr, spec.status)
                raw.append(dict(case=spec.name, arm=name, block=block, position=position, **obs))
    def profile_case(spec):
        case_counts, case_footprints, case_pairs = [], [], []
        reference = None
        for name, core in arms.items():
            if (name,spec.name) not in inputs:
                continue
            argv, env, stdout, stderr, units, dest = inputs[name,spec.name]
            select_paths(bindings[name,spec.name])
            if args.study in COUNTERS and not args.check_only:
                for sample in range(args.counter_repeats):
                    profile = dest / f'compiler-{sample}.callgrind'
                    vg = ['valgrind', '--tool=callgrind', '--cache-sim=no', '--branch-sim=no',
                          '--callgrind-out-file=' + str(profile), '--log-file=' + str(dest / f'valgrind-{sample}.log')]
                    execute([*vg, *argv], env, stdout, stderr, spec.status)
                    case_counts.append(dict(arm=name, case=spec.name, sample=sample,
                                            **observe_ir(profile, args.study == 'label-conditions')))
            objects = []
            for unit in ([] if spec.local else units):
                obj = dest / (unit.stem + '.o')
                with unit.open('rb') as stream:
                    subprocess.run([args.cc, '-O3', '-std=c11', '-fPIC', '-I', core / 'runtime', '-x', 'c', '-', '-c', '-o', obj],
                                   stdin=stream, check=True)
                objects.append(obj)
            case_footprints.append(dict(arm=name, case=spec.name, status=spec.status, generated_c_bytes=sum(p.stat().st_size for p in units),
                                        object_file_bytes=sum(p.stat().st_size for p in objects) if not spec.local else None,
                                        diagnostic_bytes=stderr.stat().st_size, exported_units=len(units)))
            if reference:
                first, earlier, old_objects = reference
                case_pairs.append(dict(case=spec.name, left=first, right=name,
                                       equal_c=sum(filecmp.cmp(x,y,shallow=False) for x,y in zip(earlier,units)),
                                       equal_objects=None if spec.local else sum(filecmp.cmp(x,y,shallow=False) for x,y in zip(old_objects,objects))))
            else:
                reference = name, units, objects
        return case_counts, case_footprints, case_pairs

    cpus = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else os.cpu_count() or 1
    parallel = args.study in PARALLEL_PROFILES and not args.full and not args.check_only
    jobs = args.jobs if args.jobs is not None else (4 if parallel else 1)
    with ThreadPoolExecutor(max_workers=min(jobs, cpus, len(selected))) as pool:
        for case_counts, case_footprints, case_pairs in pool.map(profile_case, selected):
            counts.extend(case_counts)
            footprints.extend(case_footprints)
            pairs.extend(case_pairs)
    closure_counts = {}
    if args.closure_census:
        for spec in selected:
            if len(spec.many) > 1:
                directory = inputs['after', spec.name][-1]
                closure_counts[spec.name] = census(arms['after'], directory / 'source' / spec.source, spec.many,
                                                   directory / 'closure-census.tsv', args.lake)
    return dict(study=args.study, closure_census=closure_counts, seed=args.seed, samples=blocks, selected=[s.name for s in selected],
                issuers={name: issuer_revision(core) for name, core in arms.items()},
                same_argv=args.study in SAME_ARGV, clocks=raw, callgrind=counts, products=footprints, equality=pairs)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('study', choices=FAST)
    ap.add_argument('--repo', type=Path, default=ROOT)
    ap.add_argument('--core', type=Path, default=ROOT / 'core')
    ap.add_argument('--before-core', type=Path)
    ap.add_argument('--issuer', action='append', default=[], metavar='LABEL=/path/to/core')
    ap.add_argument('--cc', default='clang-18')
    ap.add_argument('--case', action='append', default=[])
    ap.add_argument('--samples', type=int, default=4)
    ap.add_argument('--seed', type=int, default=22913)
    ap.add_argument('--counter-repeats', type=int, default=1)
    ap.add_argument('--jobs', type=int, help='concurrent independent profiles after the serial process-clock samples')
    ap.add_argument('--closure-census', action='store_true', help='count shared concrete checked bodies in multi-root selections')
    ap.add_argument('--lake', help='Lake executable for the optional post-unification closure census')
    ap.add_argument('--check-only', action='store_true')
    ap.add_argument('--full', action='store_true', help='select every original request')
    ap.add_argument('--artifacts', type=Path)
    ap.add_argument('--report', type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-compiler-exports-') as scratch:
        out=(args.artifacts or Path(scratch)).resolve(); out.mkdir(parents=True,exist_ok=True)
        result=json.dumps(run(args,out),indent=2)+'\n'
        if args.report: args.report.write_text(result)
        else: print(result,end='')

if __name__ == '__main__':
    main()
