"""Build the original fresh-string and word-ring clock programs from their source roles."""
import argparse
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.utf8_marked.prepare import issuer

INPUTS = HERE / 'inputs'
PINS = json.loads((HERE / 'profiles.json').read_text())
RECORDS = json.loads(gzip.decompress((HERE / 'originals.json.gz').read_bytes()))
CACHE = ROOT / '.research-cache' / 'xatu-source-clocks'
ROLES = {'search': ('candidate', 'packed', 'rust', 'cpp'),
         'split': ('candidate', 'fixed', 'buffered', 'rust'),
         'drain': ('candidate', 'buffer', 'owner', 'rust', 'cpp')}


def command(*argv, **kwargs):
    subprocess.run(argv, check=True, **kwargs)


def stage(args, family):
    roles = ('fixed', 'packed') if family == 'search' else ('boundary', 'buffered', 'fixed')
    sources = [(PINS['drain_runtime'], ['core/runtime'])] if family == 'drain' else [
        (PINS['text_sources'][role], ['core/std', 'core/bench/utf8-mutate', 'core/bench/utf8-owned-bytes/meter.c']) for role in roles]
    for rev, paths in sources:
        dest = args.cache / 'inputs' / rev
        if not dest.is_dir():
            dest.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=dest.parent) as temporary:
                tree = Path(temporary) / 'source'
                tree.mkdir()
                source = subprocess.check_output(['git', '-C', args.repo, 'archive', rev, '--', *paths])
                command('tar', '-xf', '-', '-C', tree, input=source)
                tree.rename(dest)


def compiler(args, pin):
    canonical = PINS['equivalent_issuer'].get(pin, pin)
    for revision, path in args.compilers.items():
        if pin.startswith(revision) or canonical.startswith(revision):
            return path
    return issuer(args, canonical)


def text_input(args, revision, unified):
    source = args.cache / 'inputs' / revision
    if unified:
        dest = args.cache / 'unified-inputs' / revision
        if not dest.is_dir():
            dest.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=dest.parent) as temporary:
                tree = Path(temporary) / 'source'
                for src in source.rglob('*.vive'):
                    target = tree / src.relative_to(source)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(re.sub(rb'(?m)^import storage[ \t]*\r?\n', b'', src.read_bytes()))
                tree.rename(dest)
        source = dest
    return source / 'core/bench/utf8-mutate/search_region.vive'


def search_actor(args, role, family, build):
    selected = 'fixed' if family == 'search' else 'boundary'
    source = selected if role in ('candidate', 'before', 'after') else role if role in PINS['text_sources'] else 'fixed'
    revision = PINS['text_sources'][source]
    pin = PINS[role] if role in ('before', 'after') else PINS['text_issuers'][source]
    core = compiler(args, pin)
    src = text_input(args, revision, role == 'after')
    issued = build / (revision[:9] + '-' + pin[:9] + '.c')
    obj = issued.with_suffix('.o')
    if not obj.is_file():
        with issued.open('w') as output:
            command(core / '.lake/build/bin/nativeC', 'export', src, 'search_region', 'vive_search',
                    '--trust-foreign-module', src, stdout=output)
        command(args.cc, *args.cflags, '-I', core / 'runtime', '-c', issued, '-o', obj)
    cpp = build / 'cpp.o'
    if not cpp.is_file():
        fixed = args.cache / 'inputs' / PINS['text_sources']['fixed'] / 'core/bench/utf8-mutate/search_cpp.cc'
        command(args.cxx, *args.cflags, '-std=c++20', '-c', fixed, '-o', cpp)
    stock = build / 'stock.a'
    if not stock.is_file():
        command(args.rustc, *args.rustflags, '--crate-type', 'staticlib', INPUTS / 'search_clock.rs', '-o', stock)
    number = {'rust': 2, 'cpp': 3}.get(role, 0)
    main = build / f'search-driver-{number}.o'
    if not main.is_file():
        command(args.cc, *args.cflags, f'-DROLE={number}', '-c', INPUTS / 'search-driver.c', '-o', main)
    meter = build / 'search-meter.o'
    if not meter.is_file():
        command(args.cc, *args.cflags, '-c', INPUTS / 'search-meter.c', '-o', meter)
    return [main, meter], [obj, cpp, stock], {'source': revision, 'issuer': pin, 'symbol': {'rust': 'search_clock_run', 'cpp': 'cpp_search'}.get(role, 'vive_search')}


def drain_actor(args, role, build):
    subject = 'dense' if role == 'candidate' else role
    main = build / 'drain-driver.o'
    if not main.is_file():
        command(args.cc, *args.cflags, '-c', INPUTS / 'drain-driver.c', '-o', main)
    obj = build / ('drain-' + subject + ('.a' if role == 'rust' else '.o'))
    if not obj.is_file():
        if role == 'rust':
            command(args.rustc, *args.rustflags, '-C', 'panic=abort', '--crate-type', 'staticlib', INPUTS / 'drain-cost.rs', '-o', obj)
        elif role == 'cpp':
            command(args.cxx, *args.cflags, '-std=c++20', '-c', INPUTS / 'drain-cost.cpp', '-o', obj)
        else:
            runtime = args.cache / 'inputs' / PINS['drain_runtime'] / 'core/runtime'
            command(args.cc, *args.cflags, '-I', runtime, '-c', INPUTS / ('drain-' + subject + '.c'), '-o', obj)
    return [main], [obj], {'source_member': 'xatu-chunk-fresh-products/' + {'cpp': 'clang', 'candidate': 'dense'}.get(role, role),
                            'runtime': PINS['drain_runtime'], 'symbol': 'xatu_drain'}


def qualify(exe, arguments, calls, digest):
    data = subprocess.check_output([exe, *map(str, arguments), str(calls)], text=True)
    observed, elapsed = map(int, data.split())
    if observed != digest or elapsed <= 0:
        raise ValueError(f'{exe} {arguments} produced {data.strip()}, expected {digest}')


def placements(exe, names):
    table = subprocess.check_output(['nm', '-S', exe], text=True).splitlines()
    result = {}
    for line in table:
        fields = line.split()
        if len(fields) == 4 and fields[-1] in names:
            address = int(fields[0], 16)
            result[fields[-1]] = {'bytes': int(fields[1], 16), 'address': address, 'mod64': address % 64}
    return result


def build_family(args, family, roles):
    stage(args, family)
    build = args.cache / 'objects'
    build.mkdir(exist_ok=True)
    padding = build / ('drain-padding.o' if family == 'drain' else 'search-padding.o')
    command(args.cc, '-c', INPUTS / padding.with_suffix('.S').name, '-o', padding)
    original = RECORDS[family]
    for role in roles:
        prefix, suffix, info = drain_actor(args, role, build) if family == 'drain' else search_actor(args, role, family, build)
        dest = args.cache / 'actors' / family / role
        dest.mkdir(parents=True, exist_ok=True)
        layouts = {}
        for layout in ('clock-first', 'clock-padded'):
            exe = dest / layout
            space = [padding] if layout == 'clock-padded' else []
            command(args.cxx, *prefix, *space, *suffix, '-ldl', '-lpthread', '-lm', '-o', exe)
            if family == 'drain':
                label = {'candidate': 'dense', 'cpp': 'clang'}.get(role, role)
                checks = [(row[2:4], row[4], row[5]) for row in original['controls'] if row[:2] == [label, layout]]
            else:
                checks = [(arguments, 1, original['digests'][str(i)]) for i, arguments in enumerate(original['config']['case_args'])]
            for arguments, calls, digest in checks:
                qualify(exe, arguments, calls, digest)
            names = ('xatu_drain',) if family == 'drain' else ('main', 'text_meter', 'vive_search', 'cpp_search', 'search_clock_run')
            symbols = placements(exe, names)
            layouts[layout] = {'qualified_inputs': len(checks), 'program_bytes': exe.stat().st_size,
                               'linked_symbols': symbols, 'symbol_bytes': symbols[info['symbol']]['bytes'],
                               'symbol_address_mod64': symbols[info['symbol']]['mod64']}
        (dest / 'receipt.json').write_text(json.dumps(info | {'role': role, 'layouts': layouts}, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=ROLES)
    parser.add_argument('--cache', type=Path, default=Path(os.environ.get('VIVE_XATU_SOURCE_CLOCKS_CACHE', CACHE)))
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--stage-only', action='store_true')
    parser.add_argument('--comparison', choices=('historical', 'unification'), default='historical')
    parser.add_argument('--role', choices=sorted({r for v in ROLES.values() for r in v} | {'before', 'after'}), action='append')
    parser.add_argument('--compiler', metavar='REVISION=CORE', action='append', default=[])
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--cxx', default='clang++')
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--lake', default='lake')
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    args.compilers = {rev: Path(path).resolve() for rev, path in (item.split('=', 1) for item in args.compiler)}
    args.cflags = ['-O3', '-march=x86-64-v3']
    args.rustflags = ['--edition=2021', '-C', 'opt-level=3', '-C', 'target-cpu=x86-64-v3']
    if args.stage_only:
        stage(args, args.family)
        return
    if args.comparison == 'unification' and args.family == 'drain':
        parser.error('the chunked word-ring source receipt retained its emitted C; select historical to recompile those measured units')
    roles = ROLES[args.family] if args.comparison == 'historical' else ('before', 'after', 'rust', 'cpp')
    if args.role and any(role not in roles for role in args.role):
        parser.error('choose a role from ' + ', '.join(roles))
    build_family(args, args.family, args.role or roles)


if __name__ == '__main__':
    main()
