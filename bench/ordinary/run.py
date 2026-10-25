"""Build the ordinary backend and compare paired, whole-invocation timings."""

import argparse
import csv
import difflib
import itertools
import json
import os
from pathlib import Path
import random
import re
import shutil
import statistics
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NATIVE = ROOT / 'bench/native'
APPS = ('colang', 'cpp', 'rust')
CASES = {'short': (17, 8191, 1024, []), 'long': (197, 4194303, 4, ['--branch-false'])}


def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def output(*args):
    return subprocess.check_output(args, text=True)


def build(out, apps):
    run('lake', 'build', 'nativeC', cwd=ROOT)
    backend = ROOT / '.lake/build/bin/nativeC'
    cc = os.environ.get('CC') or shutil.which('clang', path=os.defpath)
    cxx = os.environ.get('CXX') or shutil.which('clang++', path=os.defpath)
    rustc = os.environ.get('RUSTC', 'rustc')
    source = output(backend, HERE / 'walk.co')
    c_objects = {'runtime': NATIVE / 'runtime.c', 'host': HERE / 'host.c', 'clock': HERE / 'clock.c'}
    if 'colang-restrict' in apps:
        signature = r'(procedure_\d+\(struct co_row \*)(?:restrict )?r\)'
        baseline, count = re.subn(signature, r'\1r)', source)
        if not count:
            raise ValueError('ordinary C output has no recognized frame parameters')
        (out / 'colang.c').write_text(baseline)
        (out / 'colang-restrict.c').write_text(re.sub(signature, r'\1restrict r)', baseline))
        c_objects['colang-restrict'] = out / 'colang-restrict.c'
    else:
        (out / 'colang.c').write_text(source)
    c_objects['colang'] = out / 'colang.c'
    opts = ['-O3', '-march=x86-64-v3', '-fno-pie', '-ffunction-sections', '-fdata-sections', '-I', NATIVE]
    for name, path in c_objects.items():
        run(cc, *opts, '-std=c11', '-c', path, '-o', out / f'{name}.o')
    run(cxx, *opts, '-std=c++20', '-fno-exceptions', '-fno-rtti', '-c', HERE / 'walk.cpp', '-o', out / 'cpp.o')
    run(rustc, '--edition=2021', '--crate-type=lib', '--emit=obj', '-Copt-level=3', '-Cpanic=abort',
        '-Ctarget-cpu=x86-64-v3', '-Crelocation-model=static', HERE / 'walk.rs', '-o', out / 'rust.o')
    link = ['-static', '-pthread', '-fuse-ld=bfd', '-Wl,--gc-sections,--build-id=none']
    with (out / 'sizes.tsv').open('w') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(['app', 'app_object_text_bytes', 'binary_text_bytes', 'stripped_static_bytes'])
        for app in apps:
            objects = [out / f'{app}.o'] + ([out / 'host.o'] if app in ('cpp', 'rust') else [])
            run(cc, *link, *objects, out / 'runtime.o', '-o', out / app)
            run(cc, *link, '-Wl,--wrap=main', *objects, out / 'clock.o', out / 'runtime.o', '-o', out / f'{app}-clock')
            exe = out / app
            headers = output('readelf', '-ld', exe)
            if 'INTERP' in headers or '(NEEDED)' in headers:
                raise ValueError(f'{app} was not statically linked')
            obj_text = sum(int(v) for o in objects for v in
                           re.findall(r'^\.text(?:\.[^\s]+)?\s+(\d+)', output('size', '-A', o), re.M))
            text = int(re.search(r'^\.text\s+(\d+)', output('size', '-A', exe), re.M)[1])
            (out / f'{app}.asm').write_text(output('objdump', '-drw', out / f'{app}.o'))
            run('strip', '--strip-all', exe)
            w.writerow([app, obj_text, text, exe.stat().st_size])
    (out / 'toolchains.txt').write_text(output(cc, '--version') + output(rustc, '--version', '--verbose'))
    if 'colang-restrict' in apps:
        for name in ('colang', 'colang-restrict'):
            run(cc, *opts, '-std=c11', '-emit-llvm', '-S', out / f'{name}.c', '-o', out / f'{name}.ll')
        frame_evidence(out)


def frame_evidence(out):
    names = ('colang', 'colang-restrict')
    emitted = [(out / f'{name}.c').read_text().splitlines() for name in names]
    delta = difflib.unified_diff(*emitted, 'colang.c', 'colang-restrict.c', lineterm='')
    (out / 'source.diff').write_text('\n'.join(delta) + '\n')
    def disassembly(name):
        text = (out / f'{name}.asm').read_text()
        return text[text.index('Disassembly of section'):]
    old, new = map(disassembly, names)
    text_sections = []
    for name in names:
        clock = out / f'{name}-clock'
        section = out / f'{name}-clock.text'
        run('objcopy', '-O', 'binary', '--only-section=.text', clock, section)
        text_sections.append(section.read_bytes())
    same_elf = (out / names[0]).read_bytes() == (out / names[1]).read_bytes()
    summary = (f'Timing binary .text equal: {text_sections[0] == text_sections[1]}; '
               f'lengths: {len(text_sections[0])}, {len(text_sections[1])}.\n'
               f'Stripped standalone binaries equal: {same_elf}.\n\n')
    if old == new:
        (out / 'assembly.txt').write_text(summary + 'Both objects have this disassembly, including relocations.\n\n' + old)
    else:
        delta = difflib.unified_diff(old.splitlines(), new.splitlines(), 'colang.o', 'colang-restrict.o', lineterm='')
        (out / 'assembly.txt').write_text(summary + '\n'.join(delta) + '\n')
    excerpts = []
    for name in names:
        excerpts.append(f'{name}.ll')
        lines = (out / f'{name}.ll').read_text().splitlines()
        for i, line in enumerate(lines):
            if 'call void @llvm.experimental.noalias.scope.decl' in line or 'load i8, ptr @co_branch' in line:
                excerpts.append(line)
            if 'getelementptr inbounds i64,' in line:
                excerpts.extend(lines[i:i+3])
        excerpts.append('')
    (out / 'ir.txt').write_text('\n'.join(excerpts))


def expected(seed, steps, denied):
    rows = [{'bank': i, 'next': 0, 'word': None, 'receipts': [], 'saved': []} for i in range(6)]
    if not denied:
        # Independent oracle computes the successor analytically, with no table.
        cursor, digest = seed, 0
        for _ in range(steps):
            cursor = (5 * cursor + 1) % 4096
            digest = (33 * digest + cursor) % (1 << 64)
        rows[0].update(next=1, receipts=[0])
        rows[1]['word'], rows[2]['word'] = cursor, digest
    return {'status': 'err' if denied else 'ok', 'rows': rows}


def verify(out, apps):
    backend = ROOT / '.lake/build/bin/nativeC'
    for case, (seed, steps, _, args) in CASES.items():
        for denied in [False, True]:
            ref = expected(seed, steps, denied)
            options = args + (['--allocation-fails'] if denied else [])
            for app in apps:
                if json.loads(output(out / app, *options)) != ref:
                    raise ValueError(f'{app}: {case} refusal={denied} differs from oracle')
            if (case == 'short' or denied) and json.loads(output(backend, 'reference', HERE / 'walk.co', *options)) != ref:
                raise ValueError('raw interpreter differs from oracle')


def measure(out, cpu, blocks, apps):
    os.sched_setaffinity(0, {cpu})
    def elapsed(case, app, count):
        result = run(out / f'{app}-clock', *CASES[case][3], stdout=subprocess.DEVNULL,
                     stderr=subprocess.PIPE, env={**os.environ, 'WALK_REPEATS': str(count)})
        return int(result.stderr)
    for case in CASES:
        for app in apps:
            elapsed(case, app, max(1, CASES[case][2] // 4))
    rng = random.Random(82481)
    orders = {}
    for case in CASES:
        orders[case] = []
        while len(orders[case]) < blocks:
            perms = list(itertools.permutations(apps))
            rng.shuffle(perms)
            orders[case].extend(perms)
    samples = {case: {app: [] for app in apps} for case in CASES}
    with (out / 'timings.tsv').open('w') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(['block', 'case', 'ordinal', 'app', 'repeats', 'elapsed_ns'])
        for block in range(blocks):
            cases = list(CASES)
            rng.shuffle(cases)
            for case in cases:
                count = CASES[case][2]
                for ordinal, app in enumerate(orders[case][block]):
                    ns = elapsed(case, app, count)
                    samples[case][app].append(ns / count)
                    w.writerow([block, case, ordinal, app, count, ns])
    numerator = 'colang-restrict' if 'colang-restrict' in apps else 'colang'
    for case, readings in samples.items():
        for app, vals in readings.items():
            ratios = [a/b for a,b in zip(readings[numerator], vals)]
            q1, _, q3 = statistics.quantiles(ratios, method='inclusive')
            print(f'{case} {app}: {statistics.median(vals):.0f} ns, {numerator}/{app} paired median '
                  f'{statistics.median(ratios):.3f}x (IQR {q1:.3f}–{q3:.3f})')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--cpu', type=int, required=True)
    p.add_argument('--blocks', type=int, default=24)
    p.add_argument('--frames', action='store_true', help='match emitted frame signatures with and without C restrict')
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    apps = APPS + (('colang-restrict',) if args.frames else ())
    build(args.out, apps)
    verify(args.out, apps)
    measure(args.out, args.cpu, args.blocks, apps)
