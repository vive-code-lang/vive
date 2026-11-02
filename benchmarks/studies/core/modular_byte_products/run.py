"""Replay the original checked and low-byte arithmetic regions against their native controls."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(ROOT), str(ROOT / 'core/bench/owned-vector')]
from benchmarks.studies.core.checked_lanes.issuers import prepare
from benchmarks.studies.stdlib.text_program import direct_programs
from benchmarks.toolchain_sources import issuer_lock
from scoped_ir import read

INPUT = HERE / 'inputs'
ISSUERS = {'historical': {'held': '1e800d26', 'new': 'e6940eed'},
           'matched': {'held': 'before', 'new': 'after'}}
ROOTS = {'products': ('masked', 'checked', 'affine'), 'checked': ('checked',), 'modes': ('transform',)}


def native_rust(args, version):
    if version == 'unrecorded':
        return args.checked_rustc or native_rust(args, '1.95.0')
    if version == '1.75.0':
        return args.rustc_175
    return args.rustc_195 or subprocess.check_output(['rustup', 'which', '--toolchain', '1.95.0', 'rustc'], text=True).strip()


def emit(cache, core, role, panel):
    source_name = 'modes.vive' if panel == 'modes' else 'products.vive'
    directory = cache / 'units' / role
    units = []
    with issuer_lock(directory):
        directory.mkdir(parents=True, exist_ok=True)
        source = directory / source_name
        body = (INPUT / source_name).read_text()
        source.write_text(body.replace('import storage\n', '') if role == 'after' else body)
        for root in ROOTS[panel]:
            unit = directory / (root + '.c')
            if not unit.exists():
                with tempfile.TemporaryDirectory(dir=directory) as temporary:
                    product = Path(temporary) / unit.name
                    with product.open('wb') as out:
                        subprocess.run([core / '.lake/build/bin/nativeC', 'export', source, root, 'vive_' + root],
                                       stdout=out, check=True)
                    product.replace(unit)
            units.append(unit)
    return units


def grade_modes(library, cases):
    lib = ctypes.CDLL(str(library))
    byte = ctypes.c_uint8
    transform = lib.vive_transform
    transform.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t,
                          ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
    transform.restype = ctypes.c_bool
    for case in cases:
        source, output, count, mode, key, alias = case['input']
        src, dst = bytes.fromhex(source), bytes.fromhex(output)
        a = (byte * max(1, len(src)))(*src)
        b = a if alias else (byte * max(1, len(dst)))(*dst)
        status = transform(a, len(src), b, len(dst), count, mode, key)
        observed = [bool(status), bytes(b[:len(dst)]).hex()]
        if observed != case['result']:
            raise RuntimeError((library, case['input'], observed, case['result']))
    return len(cases)


def build(args, catalog, name):
    spec = catalog['programs'][name]
    base = args.cache / 'modular-byte-products'
    role = ISSUERS[args.comparison].get(spec['role'], 'native')
    out = base / 'programs' / role / name
    if spec['rust'] == 'unrecorded' and args.checked_rustc:
        version = subprocess.check_output([args.checked_rustc, '--version'], text=True).split()[1]
        out = out.with_name(out.name + '-rust-' + version)
    with issuer_lock(out):
        receipt = out / 'build.json'
        if receipt.is_file():
            return out / spec['executable'], json.loads(receipt.read_text())
        out.mkdir(parents=True, exist_ok=True)
        compiler = spec['compiler']
        include = []
        if role != 'native':
            core = args.sdk.get(role) or prepare(args.repo, args.cache, role, lake=args.lake)
            include = ['-I', core / 'runtime']
            sources = emit(base, core, role, spec['panel'])
        else:
            if compiler == 'rustc':
                compiler = native_rust(args, spec['rust'])
            sources = [INPUT / filename for filename in spec['original_sources']]
        library = out / spec['library']
        subprocess.run([compiler, *spec['flags'], *include, *sources, '-o', library], check=True)
        executable = out / spec['executable']
        link = ['clang-18', *spec['host_flags'], INPUT / spec['host'], '-L', out, '-Wl,-rpath,$ORIGIN', '-l:' + library.name]
        subprocess.run([*link, '-o', executable], check=True)
        result = {'producer': role, 'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]}
        if spec['panel'] == 'products':
            oracle = out / 'exhaustive'
            subprocess.run(['clang-18', '-O2', INPUT / 'exhaustive.c', '-L', out, '-Wl,-rpath,$ORIGIN',
                            '-l:' + library.name, '-o', oracle], check=True)
            grade = subprocess.check_output([oracle], text=True).strip()
            if grade != 'checked=131072 partial=125148 projected=786432 affine=1296':
                raise RuntimeError((oracle, grade))
            result['exhaustive'] = grade
        if spec['panel'] == 'modes':
            result['functional_histories'] = grade_modes(library, catalog['mode_cases'])
        receipt.write_text(json.dumps(result, indent=2) + '\n')
    return executable, result


def select(args, catalog):
    rows = []
    for frame in catalog['frames']:
        program = catalog['programs'][frame['program']]
        if args.panel and args.panel != frame['panel']:
            continue
        if args.cc and args.cc != program['compiler']:
            continue
        if args.isa and args.isa != program['isa']:
            continue
        if args.operands and list(map(int, args.operands.split(','))) != frame['argv']:
            continue
        if not (args.all or args.panel or args.cc or args.isa or args.operands):
            if (frame['panel'] not in ('products', 'affine-controls') or frame['argv'] != [7, 64]
                or program['isa'] != 'avx2' or program['compiler'] not in ('clang-18', 'clang++-18', 'rustc')):
                continue
        rows.append(frame)
    if not rows:
        raise ValueError('No original modular-byte profile matches this selection')
    return rows


def measure(args, frame, executable, output):
    profile = output / frame['panel'] / frame['original_profile']
    profile.parent.mkdir(parents=True, exist_ok=True)
    argv = [executable, *map(str, frame['argv'])]
    command = argv if args.check_only else ['valgrind', '--tool=callgrind', '--instr-atstart=no',
                                            '--callgrind-out-file=' + str(profile), *argv]
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as child:
        stdout, stderr = child.communicate()
        if child.returncode or stdout.strip() != frame['output']:
            raise RuntimeError((frame['program'], frame['argv'], child.returncode, stdout, stderr[-800:]))
        result = {'panel': frame['panel'], 'program': frame['program'], 'argv': frame['argv'],
                  'output': stdout.strip(), 'original_Ir': frame['Ir']}
        if not args.check_only:
            pid, ir, _ = read(profile)
            if pid != child.pid or ir <= 0 or ir >= 2**63:
                raise RuntimeError((profile, child.pid, pid, ir))
            result['Ir'] = ir
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--cache', type=Path, default=ROOT / '.research-cache/benchmarks/checked-lanes')
    parser.add_argument('--lake', default=os.environ.get('LAKE', 'lake'))
    parser.add_argument('--sdk', action='append', default=[], metavar='ROLE=CORE_DIR')
    parser.add_argument('--rustc-175', default='/usr/bin/rustc')
    parser.add_argument('--rustc-195')
    parser.add_argument('--checked-rustc', help='select rustc for the checked-control command whose original version was unrecorded')
    parser.add_argument('--comparison', choices=ISSUERS, default='historical')
    parser.add_argument('--all', action='store_true')
    parser.add_argument('--panel', choices=('products', 'affine-controls', 'checked', 'modes'))
    parser.add_argument('--cc', choices=('clang-18', 'gcc-13', 'clang++-18', 'g++-13', 'rustc'))
    parser.add_argument('--isa', choices=('sse', 'avx2', 'x86-64'))
    parser.add_argument('--operands', help='comma-separated pair passed to the original marker host')
    parser.add_argument('--check-only', action='store_true')
    parser.add_argument('--history', action='store_true')
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    args.sdk = {role: Path(path) for role, path in (v.split('=', 1) for v in args.sdk)}
    start = time.perf_counter()
    with gzip.open(HERE / 'original.json.gz', 'rt') as f:
        catalog = json.load(f)
    frames = select(args, catalog)
    if args.history:
        for frame in frames:
            print(frame['program'], *frame['argv'], frame['Ir'], frame['output'])
        return
    with tempfile.TemporaryDirectory(prefix='mp-', dir='/tmp') as scratch:
        work = Path(scratch)
        output = args.out or work / 'results'
        names = list(dict.fromkeys(frame['program'] for frame in frames))
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            built = dict(zip(names, pool.map(lambda name: build(args, catalog, name), names), strict=True))
            paths = direct_programs(work, {i: (built[f['program']][0], f['argv0_bytes']) for i, f in enumerate(frames)})
            rows = list(pool.map(lambda job: measure(args, job[1], paths[job[0]], output), enumerate(frames)))
        report = {'comparison': args.comparison, 'check_only': args.check_only, 'programs': {k: r for k, (_, r) in built.items()},
                  'rows': rows, 'seconds': time.perf_counter() - start}
        if args.out:
            (output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
        exact = sum('Ir' in row and row['Ir'] == row['original_Ir'] for row in rows)
        print(f'{len(rows)} complete output frames, {len(built)} source-built programs, '
              f'{sum("Ir" in row for row in rows)} marked regions, {exact} exact original Ir, {report["seconds"]:.3f} s')


if __name__ == '__main__':
    main()
