"""Build the original ordered-set and map clock subjects from pinned Git sources."""
import argparse
from dataclasses import dataclass
import subprocess
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, build_issuer, issuer_lock, restore_program

BASE_HINT = 'e3d87918f1836feac9c0ebe886cdf89fcd0adefb'
OUTER_HINT = '5cb5dd54f8b740d6d01ec0a33cddfa603e28edf4'
TYPED_HINT = '0855be5ff3f6357af479a2ca02af0e6423fac3bd'
CLEAR = '05b10261fb1d114445fa035ecf180e1f1fa745f0'
REUSE = 'a20978bc6137c24ea085d67b22b9861f7071eb32'
REPLACE = '2bfa09a4bd2599518afa0f7fd4c3d5172119674c'
INTEGRATED = 'bd0755a46e27ec04b46712c2ad2b75fd98e202de'
BEFORE = 'b5df8260c36f9208b1617c1a51c9fc84aace0bed'
AFTER = 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'

ISSUERS = {'original-hint': BASE_HINT, 'typed-hint': TYPED_HINT, 'clear-replace': CLEAR,
           'before': BEFORE, 'after': AFTER}


def issuer(repo, cache, name, lake):
    options = {'base': BASE_HINT, 'patch': HERE / 'sources/typed-issuer.patch'} if name == 'typed-hint' else {}
    return build_issuer(repo, cache, ISSUERS[name], lake, **options)


@dataclass(frozen=True)
class Subject:
    revision: str
    compiler: str
    directory: str
    patch: str | None = None


SUBJECTS = {
    'original': Subject(BASE_HINT, 'original-hint', 'btree-set-algebra'),
    'outer': Subject(OUTER_HINT, 'original-hint', 'btree-set-algebra', 'outer.patch'),
    'typed': Subject(TYPED_HINT, 'typed-hint', 'btree-set-algebra', 'typed.patch'),
    'retain-clear': Subject(CLEAR, 'clear-replace', 'btree-into'),
    'release-clear': Subject(REUSE, 'clear-replace', 'btree-into'),
    'replace': Subject(REPLACE, 'clear-replace', 'btree-order'),
    'integrated-clear': Subject(INTEGRATED, 'clear-replace', 'btree-into'),
    'integrated-replace': Subject(INTEGRATED, 'clear-replace', 'btree-order'),
}


@dataclass(frozen=True)
class Export:
    source: str
    entry: str
    symbol: str
    stock: str
    rust_symbol: str


EXPORTS = {
    'scan': Export('set_algebra.vive', 'set_algebra_run', 'vive_set_algebra', 'hint-stock.rs', 'run_set_algebra'),
    'query': Export('hint-client.vive', 'hint_client_run', 'vive_hint_client', 'hint-stock.rs', 'run_hint_client'),
    'map_clear': Export('clear_clock.vive', 'map_clear_run', 'vive_map_clear', 'clear_clock.rs', 'run_map_clear'),
    'set_clear': Export('clear_clock.vive', 'set_clear_run', 'vive_set_clear', 'clear_clock.rs', 'run_set_clear'),
    'replace': Export('keys.vive', 'replace_clock', 'vive_replace', 'stock.rs', 'run_replace'),
}


def snapshot(repo, cache, name, unified):
    subject = SUBJECTS[name]
    target = cache / 'ordered-history' / 'sources' / name / ('unified' if unified else 'original')
    with issuer_lock(target):
        stamp = target / 'ready'
        if not stamp.exists():
            bench = target / 'core/bench' / subject.directory
            base = BASE_HINT if subject.patch else subject.revision
            paths = ['core/std', 'core/bench/' + subject.directory, 'core/bench/owned-vector/driver.c',
                     'core/bench/owned-vector/alloc_audit.c']
            target.mkdir(parents=True, exist_ok=True)
            archive(repo, base, paths, target)
            if subject.directory == 'btree-into':
                restore_program(repo, base, 'core/bench/btree-into/clear_clock.vive', target)
            if subject.patch:
                apply_patch(target, HERE / 'sources' / subject.patch)
            if subject.directory == 'btree-set-algebra':
                for source, fragment, joined in [('algebra.vive', 'hint-client.vive', 'hint-client.vive'),
                                                 ('stock.rs', 'hint-client.rs', 'hint-stock.rs')]:
                    (bench / joined).write_bytes((bench / source).read_bytes() + (HERE / 'sources' / fragment).read_bytes())
            if unified:
                # The unified frontend supplies the storage vocabulary implicitly.
                for source in (target / 'core').rglob('*.vive'):
                    body = source.read_bytes()
                    if b'import storage\n' in body:
                        source.write_bytes(body.replace(b'import storage\n', b''))
            stamp.write_text(subject.revision + '\n')
    return target / 'core/bench'


def link(cc, kernel, driver, symbol, target):
    for layout, inputs in [('clock-first', [driver, kernel]), ('kernel-first', [kernel, driver])]:
        subprocess.run([cc, '-Wl,-u,' + symbol, *inputs, '-pthread', '-lm', '-ldl',
                        '-o', target / layout], check=True)


def build(args, subject_name, provider, kind):
    subject = SUBJECTS[subject_name]
    export = EXPORTS[kind]
    target = args.cache / 'ordered-history' / 'programs' / subject_name / provider / kind
    with issuer_lock(target):
        if (target / 'ready').exists():
            return target
        target.mkdir(parents=True, exist_ok=True)
        source = snapshot(args.repo, args.cache, subject_name, provider == 'after')
        bench = source / subject.directory
        clock = source / 'owned-vector'
        flags = ['-O3', '-std=c11', '-march=x86-64-v3']
        linker = args.cxx if provider == 'cpp' else args.cc
        if provider == 'rust':
            symbol = export.rust_symbol
            kernel = target.parent / 'stock.a'
            with issuer_lock(kernel):
                if not kernel.is_file():
                    cfg = [] if kind.endswith('_clear') else ['--cfg', 'vive_clock']
                    subprocess.run([args.rustc, '--edition=2021', '--crate-type=staticlib', *cfg, '-Copt-level=3',
                                    '-Cpanic=abort', '-Ctarget-cpu=x86-64-v3', bench / export.stock, '-o', kernel], check=True)
        elif provider == 'cpp':
            symbol = 'cpp_' + kind
            kernel = target.parent / 'stock.o'
            with issuer_lock(kernel):
                if not kernel.is_file():
                    control = 'set_algebra.cpp' if kind in ('query', 'scan') else 'map_set.cpp'
                    subprocess.run([args.cxx, '-O3', '-std=c++17', '-march=x86-64-v3', '-c',
                                    HERE / control, '-o', kernel], check=True)
        else:
            symbol = export.symbol
            name = subject.compiler if provider == 'historical' else provider
            core = args.sdk.get(name) or issuer(args.repo, args.cache, name, args.lake)
            native = core / '.lake/build/bin/nativeC'
            unit, kernel = target / (kind + '.c'), target / (kind + '.o')
            with unit.open('wb') as out:
                subprocess.run([native, 'export', bench / export.source, export.entry, symbol], stdout=out, check=True)
            subprocess.run([args.cc, *flags, '-DVIVE_OBSERVE=0', '-I', core / 'runtime', '-c', unit, '-o', kernel], check=True)
        driver = target / 'driver.o'
        subprocess.run([args.cc, *flags, '-DKERNEL=' + symbol, '-c', clock / 'driver.c', '-o', driver], check=True)
        link(linker, kernel, driver, symbol, target)
        audit_driver, audit = target / 'audit-driver.o', target / 'audit.o'
        subprocess.run([args.cc, *flags, '-DKERNEL=' + symbol, '-DOWNED_ALLOC_AUDIT=1', '-c', clock / 'driver.c',
                        '-o', audit_driver], check=True)
        subprocess.run([args.cc, *flags, '-c', clock / 'alloc_audit.c', '-o', audit], check=True)
        subprocess.run([linker, audit_driver, audit, kernel, '-pthread', '-lm', '-ldl', '-o', target / 'owners'], check=True)
        (target / 'ready').write_text(subject.revision + '\n')
    return target


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--cache', type=Path, required=True)
    parser.add_argument('--issuer', choices=ISSUERS, required=True)
    parser.add_argument('--lake', default='lake')
    args = parser.parse_args()
    print(issuer(args.repo, args.cache, args.issuer, args.lake))
