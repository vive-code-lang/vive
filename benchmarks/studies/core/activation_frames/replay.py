#!/usr/bin/env python3
"""Measure retained recursive buffers, checked continuations and physical stack limits."""
import argparse
import json
import os
from pathlib import Path
import random
import resource
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CASE = ROOT / 'benchmarks/cases/core/runtime/activation_frames'
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.resources.issuer import Issuer, elf

DEPTHS = (0, 1, 32, 33, 255, 1024)
PROFILES = {'clang': ('clang-18', 'clang++-18'), 'gcc': ('gcc', 'g++')}


def build(out, args):
    issuers = {name: Issuer(path.resolve()) for name, path in (
        ('after', args.core), ('before', args.before_core), ('original', args.original_core),
        ('framed', args.framed_core)) if path}
    units = {}
    framed = HERE / 'history/alternating-explicit.vive'
    for arm, issuer in issuers.items():
        source = framed if arm == 'framed' else CASE / 'alternating.vive'
        if arm == 'original':
            # The original issuer has no third call continuation.
            source = out / 'alternating.vive'
            source.write_text(framed.read_text().replace('recover recover', 'recover')
                              .replace('refused refused', 'refused'))
        units[arm] = issuer.export(source, 'root', 'vive_' + arm, out / arm)
    rust = out / 'controls-rust.a'
    subprocess.run([args.rustc, '--edition=2021', '--crate-type=staticlib', 
                    '-C', 'opt-level=3', '-C', 'codegen-units=1', '-C', 'panic=abort',
                    CASE / 'baseline.rs', '-o', rust], check=True)
    flags = ['-O3', '-ffunction-sections', '-fdata-sections']
    images, sizes = {}, []
    profiles = PROFILES if args.profile == 'both' else {args.profile: PROFILES[args.profile]}
    for profile, (cc, cxx) in profiles.items():
        d = out / profile
        d.mkdir()
        cpp = d / 'controls-cpp.o'
        subprocess.run([cxx, *flags, '-std=c++17', '-c', CASE / 'baseline.cpp', '-o', cpp], check=True)
        objects = {name: (name, obj) for name, obj in [('cpp_direct', cpp), ('cpp_iterative', cpp),
                                                      ('rust_direct', rust), ('rust_iterative', rust)]}
        for name, unit in units.items():
            obj = d / (name + '.o')
            subprocess.run([cc, *flags, '-std=c11', '-include', HERE / 'hooks.h', '-I', issuers[name].core / 'runtime',
                            '-c', unit, '-o', obj], check=True)
            objects[name] = ('vive_' + name, obj)
            sizes.append(dict(profile=profile, arm=name, product='compiled unit', generated_c_bytes=unit.stat().st_size, **elf(obj)))
        for mode in ('timed', 'audit'):
            macro = ['-DCOUNT_ALLOC'] if mode == 'audit' else []
            alloc = d / (mode + '-alloc.o')
            subprocess.run([cc, *flags, *macro, '-std=c11', '-c', HERE / 'allocator.c', '-o', alloc], check=True)
            for name, (symbol, obj) in objects.items():
                driver, exe = d / (mode + '-' + name + '.o'), d / (mode + '-' + name)
                subprocess.run([cc, *flags, *macro, '-std=c11', '-DRUN=' + symbol, '-c', HERE / 'driver.c', '-o', driver], check=True)
                subprocess.run([cxx, '-Wl,--gc-sections', '-Wl,--build-id=none', '-s', driver, alloc, obj,
                                '-ldl', '-lpthread', '-lm', '-o', exe], check=True)
                images[profile, name, mode] = exe
                if mode == 'timed':
                    sizes.append(dict(profile=profile, arm=name, product='linked clock', **elf(exe)))
    return images, sizes, {arm: issuer.revision for arm, issuer in issuers.items()}


def limited_stack():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_STACK, (512 * 1024, 512 * 1024))


def measure(out, args):
    images, sizes, revisions = build(out, args)
    data, clocks, stacks = [], [], []
    depths = (0, 1, 33) if args.check_only else DEPTHS
    for (profile, arm, mode), image in images.items():
        if mode == 'audit':
            for depth in depths:
                acquired, released, _, checksum = map(int, subprocess.check_output([image, str(depth), '2']).split())
                data.append(dict(profile=profile, arm=arm, depth=depth, calls=2, warmups=1,
                                 acquisitions=acquired, releases=released, checksum=checksum))
        elif args.stack or args.full:
            child = subprocess.run([image, '25000', '1'], preexec_fn=limited_stack, capture_output=True)
            if arm in ('framed', 'cpp_iterative', 'rust_iterative'):
                child.check_returncode()
            if child.returncode not in (0, -11, -6):
                raise RuntimeError((image, child.returncode, child.stderr.decode(errors='replace')))
            stacks.append(dict(profile=profile, arm=arm, depth=25000, stack_bytes=512 * 1024,
                               status=child.returncode, checksum=int(child.stdout.split()[1]) if not child.returncode else None))
    if not args.check_only:
        samples = args.samples if args.samples is not None else (24 if args.full else 4)
        for block in range(samples):
            cells = [(p, arm, d, img) for (p, arm, mode), img in images.items() if mode == 'timed' for d in depths]
            if args.full:
                for row in stacks:
                    if row['status'] == 0:
                        p, arm = row['profile'], row['arm']; cells.append((p, arm, 25000, images[p, arm, 'timed']))
            random.Random(args.seed + block).shuffle(cells)
            for profile, arm, depth, image in cells:
                budget = 125000 if args.full else 4096
                calls = max(8 if args.full else 2, budget // depth) if depth else 2 * budget
                ns, checksum = map(int, subprocess.check_output([image, str(depth), str(calls)]).split())
                clocks.append(dict(block=block, profile=profile, arm=arm, depth=depth, calls=calls, elapsed_ns=ns, checksum=checksum))
    return dict(study='core-activation-frame-cost', issuers=revisions, sizes=sizes, data_buffers=data,
                stack_outcomes=stacks, measurements=clocks, seed=args.seed, check_only=args.check_only)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--core', type=Path, default=ROOT / 'core')
    ap.add_argument('--before-core', type=Path)
    ap.add_argument('--original-core', type=Path)
    ap.add_argument('--framed-core', type=Path)
    ap.add_argument('--profile', choices=('clang', 'gcc', 'both'), default='clang')
    ap.add_argument('--rustc', default=os.environ.get('RUSTC', 'rustc'))
    ap.add_argument('--seed', type=int, default=4107)
    ap.add_argument('--samples', type=int)
    ap.add_argument('--stack', action='store_true', help='run depth 25,000 on a 512 KiB stack')
    ap.add_argument('--full', action='store_true', help='24 original-scale blocks and bounded-stack controls')
    ap.add_argument('--check-only', action='store_true')
    ap.add_argument('--report', type=Path)
    ap.add_argument('--artifacts', type=Path)
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-activation-frames-') as scratch:
        out = (args.artifacts or Path(scratch)).resolve(); out.mkdir(parents=True, exist_ok=True)
        result = json.dumps(measure(out, args), indent=2) + '\n'
        if args.report:
            args.report.write_text(result)
        else:
            print(result, end='')

if __name__ == '__main__':
    main()
