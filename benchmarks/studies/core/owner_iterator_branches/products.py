"""Issue the original checked traversal and link the real resident query in either order."""
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess

from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_program

ORIGINAL = '93f2f51ae98c758dddaf8f42621b85ac4bdf93dd'
ORDERED = '5e4583856791965cf4a8b9f4311c4b6e00da4f06'
MEASURED_ORDERED = '0d5643cf008c86fbd37ff0b82f2721402e9ab861'
ISSUER = '20254fbc7e978ec9b85394f6779ec9d6a59e10d8'
REPORT = '0114c3b43df87f92cde021890988d9d9d5cccef2'
BEFORE = 'b5df8260c36f9208b1617c1a51c9fc84aace0bed'
AFTER = 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'
TRAVERSAL = 'core/bench/slice-iter/traversal'
RESOLVER = 'core/bench/slice-match/query-only/Worker.lean'
FIXTURE = 'core/bench/slice-chunks/traversal/fixture.c'
BRIDGE = 'core/bench/slice-match/query-only/bridge.c'
DRIVER = 'core/bench/owned-vector/driver.c'
CFLAGS = ['-O3', '-std=c11', '-march=x86-64-v3']
ROLES = ('original', 'candidate', 'before', 'after', 'rust', 'cpp')


@dataclass(frozen=True)
class QuerySource:
    revision: str
    directory: str
    issuer: str
    cpp: Path | None = None
    patch: Path | None = None


ITERATOR = QuerySource(ORIGINAL, TRAVERSAL, ISSUER)


def command(argv, **options):
    args = list(map(str, argv))
    result = subprocess.run(args, text=True, capture_output=True, **options)
    if result.returncode:
        raise RuntimeError(f"{' '.join(args)}\n{result.stderr or result.stdout}")
    return result.stdout


def core_roles(args, source=ITERATOR):
    return {'original': (source.issuer, args.original_core), 'candidate': (ORDERED, args.candidate_core),
            'before': (BEFORE, args.before_core), 'after': (AFTER, args.core)}


def compiler(args, role, source=ITERATOR):
    revision, supplied = core_roles(args, source)[role]
    core = supplied.resolve() if supplied else prepare_core(args.repo, args.issuer_cache, revision)
    backend = core / '.lake/build/bin/nativeC'
    if not backend.is_file():
        with issuer_lock(core.parent / 'owner-iterator-nativeC'):
            if not backend.is_file():
                subprocess.run(['lake', 'build', 'nativeC'], cwd=core, check=True)
    return core, revision


def build(args, out, roles, kinds, source=ITERATOR):
    inputs = out / 'inputs'
    inputs.mkdir(parents=True, exist_ok=True)
    archive(args.repo, source.revision, [FIXTURE, BRIDGE, DRIVER, source.directory + '/stock.rs'], inputs)
    cpp = TRAVERSAL + '/owner-order/stock.cpp'
    archive(args.repo, REPORT, [cpp], inputs)
    current = out / 'current-fixture'
    archive(args.repo, '5b33a3790', [FIXTURE], current)
    driver, bridge = out / 'driver.o', out / 'bridge.o'
    command([args.clang, *CFLAGS, '-DPREPARE=prepare_query', '-DKERNEL=run_query',
             '-c', inputs / DRIVER, '-o', driver])
    command([args.clang, *CFLAGS, '-c', inputs / BRIDGE, '-o', bridge])
    workers = {}
    for role in roles:
        target = out / role
        target.mkdir(exist_ok=True)
        if role not in ('cpp', 'rust'):
            core, issuer = compiler(args, role, source)
            program = restore_program(args.repo, source.revision, source.directory + '/workload.vive',
                                      target, unified=(role == 'after'))
            if source.patch:
                apply_patch(target, source.patch, '--whitespace=nowarn')
            archive(args.repo, issuer, [RESOLVER], target)
            lean_env = dict(os.environ, LEAN_PATH=str(core / '.lake/build/lib/lean'))
        for kind in kinds:
            group = target / kind
            group.mkdir(exist_ok=True)
            owner = kind.endswith('_owner')
            kernel = group / 'worker.o'
            linker = args.clang
            if role == 'rust':
                kernel = group / 'stock.a'
                flags = ['--edition=2021', '--crate-type=staticlib', '-Copt-level=3',
                         '-Ctarget-cpu=x86-64-v3', '-Cpanic=abort']
                command([args.rustc, *flags, *(['--cfg', 'owner'] if owner else []),
                         inputs / source.directory / 'stock.rs', '-o', kernel])
            elif role == 'cpp':
                linker = args.clangxx
                command([linker, '-O3', '-std=c++20', '-march=x86-64-v3', f'-DOWNER={int(owner)}',
                         '-I', (inputs / cpp).parent, '-c', source.cpp or inputs / cpp, '-o', kernel])
            else:
                symbol = command(['lean', '--run', target / RESOLVER, program, kind, 'traverse'],
                                 cwd=core, env=lean_env).strip()
                workers[role + '/' + kind] = symbol
                unit = command([core / '.lake/build/bin/nativeC', 'export', program, kind, 'vive_' + kind], cwd=core)
                (group / 'unit.c').write_text(unit)
                fixture = (current if role in ('before', 'after') else inputs) / FIXTURE
                command([args.clang, *CFLAGS, '-I', core / 'runtime', '-I', group, f'-DOWNER={int(owner)}',
                         '-DTRAVERSE=' + symbol, '-DVIVE_OBSERVE=0', '-c', fixture, '-o', kernel])
            for layout in ('clock-first', 'kernel-first'):
                objects = (driver, bridge, kernel) if layout == 'clock-first' else (kernel, bridge, driver)
                image = group / layout
                command([linker, '-Wl,-u,state_query', *objects, '-pthread', '-lm', '-ldl', '-o', image])
    return workers


def prepared(args, directory, roles, kinds, versions, source=ITERATOR):
    """Prepare each requested actor once, including both of its link layouts."""
    directory.mkdir(parents=True, exist_ok=True)
    manifest = directory / 'products.json'
    with issuer_lock(directory / 'prepare'):
        known = json.loads(manifest.read_text()) if manifest.exists() and not args.fresh else {}
        needs = {}
        for role in roles:
            issuer, supplied = core_roles(args, source).get(role, ('', None))
            tool = {'rust': 'rustc', 'cpp': 'clang++'}.get(role, 'clang')
            identity = dict(source=REPORT if role == 'cpp' and not source.cpp else source.revision,
                            issuer=issuer, core=str(supplied.resolve()) if supplied else None,
                            cc=versions['clang'], tool=versions[tool], flags='O3 x86-64-v3')
            if role == 'cpp' and source.cpp:
                identity['control'] = source.cpp.name
            if role not in ('rust', 'cpp') and source.patch:
                identity['source_control'] = source.patch.name
            if known.get(role, {}).get('identity') != identity:
                known[role] = dict(identity=identity, workers={})
            missing = tuple(kind for kind in kinds if kind not in known[role]['workers'])
            if missing:
                needs.setdefault(missing, []).append(role)
        for missing, providers in needs.items():
            workers = build(args, directory, providers, missing, source)
            for role in providers:
                for kind in missing:
                    known[role]['workers'][kind] = workers.get(role + '/' + kind)
        temporary = manifest.with_suffix('.tmp')
        temporary.write_text(json.dumps(known, indent=2) + '\n')
        temporary.replace(manifest)
    images = {(role, kind, layout): directory / role / kind / layout for role in roles for kind in kinds
              for layout in ('clock-first', 'kernel-first')}
    workers = {role + '/' + kind: known[role]['workers'][kind] for role in roles for kind in kinds
               if known[role]['workers'][kind] is not None}
    return images, workers
