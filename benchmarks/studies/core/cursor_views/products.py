"""Build the original vector iterator and drain products in both link orders."""
from pathlib import Path
import json
import runpy
import shutil
import subprocess
import tempfile

from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_program

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / 'sources.json').read_text())
FIXTURE = Path('core/bench/vector-cursor-slice')
LIBRARY = 'core/std/vector_into_iter.vive'
FLAGS = ['-O3', '-march=x86-64-v3']
CFLAGS = [*FLAGS, '-std=c11']
LAYOUTS = ('clock-first', 'kernel-first')
KINDS = ('cursor_word', 'cursor_owner')


def command(argv, **options):
    result = subprocess.run(list(map(str, argv)), capture_output=True, text=True, **options)
    if result.returncode:
        raise RuntimeError(f"{' '.join(map(str, argv))}\n{result.stderr}")
    return result.stdout


def controls(args):
    root = (args.controls or args.cache / 'controls').resolve()
    with issuer_lock(root):
        if not root.is_dir():
            paths = [str(FIXTURE / name) for name in ('clock.rs', 'clock.cpp', 'measure.py')]
            paths.extend(['core/bench/owned-vector/driver.c', 'core/bench/owned-vector/paired_lifecycle.py',
                          'core/bench/algorithms/measure.py', 'core/bench/btree-into/sample_clear.py'])
            with tempfile.TemporaryDirectory(dir=args.cache) as temp:
                staged = Path(temp) / 'tree'
                archive(args.repo, PINS['single'], paths, staged)
                staged.rename(root)
    return root


def model(root):
    return runpy.run_path(str(root / FIXTURE / 'measure.py'))['model']


def issuer(args, role):
    key = {'field': 'single', 'window': 'reviewed', 'fd05': 'stock'}.get(role, role)
    if args.state_issuer and role in ('stock', 'single', 'field'):
        key = args.state_issuer
    core = getattr(args, key + '_core') or prepare_core(args.repo, args.issuer_cache, PINS[key])
    binary = core / '.lake/build/bin/nativeC'
    if not binary.is_file():
        with issuer_lock(core.parent / 'cursor-nativeC'):
            subprocess.run(['lake', 'build', 'nativeC'], cwd=core, check=True)
    return core


def source_pin(role):
    key = {'stock': 'stock_program', 'window': 'reviewed', 'first': 'first', 'fd05': 'stock'}.get(role, 'single')
    return PINS[key]


def checked(args, role, target):
    program = source_pin(role)
    view = target / 'source'
    unified = role == 'after' or args.state_issuer == 'after'
    source = restore_program(args.repo, program, str(FIXTURE / 'workload.vive'), view, unified=unified)
    core = issuer(args, role)
    runtime = core / 'runtime'
    if role == 'field':
        with tempfile.TemporaryDirectory(dir=target) as temp:
            original = restore_program(args.repo, PINS['field_library'], LIBRARY, Path(temp), unified=unified)
            shutil.copyfile(original, view / LIBRARY)
        apply_patch(view, HERE / 'field-reader.patch', '--whitespace=nowarn')
    if role == 'window':
        runtime = view / 'core/runtime'
        shutil.copytree(core / 'runtime', runtime, dirs_exist_ok=True)
        apply_patch(view, HERE / 'window-bounds.patch', '--whitespace=nowarn')
    objects = {}
    for kind in KINDS:
        symbol = 'vive_' + kind
        unit = target / (kind + '.c')
        unit.write_text(command([core / '.lake/build/bin/nativeC', 'export', source, kind, symbol], cwd=core))
        obj = target / (kind + '.o')
        command([args.cc, *CFLAGS, '-I', runtime, '-DVIVE_OBSERVE=0', '-c', unit, '-o', obj])
        objects[kind] = (obj, symbol, args.cc)
    return objects


def stock(args, root, role, target):
    if role == 'rust':
        body = target / 'stock.a'
        command([args.rustc, '--edition=2021', '--crate-type=staticlib', '-Copt-level=3',
                 '-Ctarget-cpu=x86-64-v3', '-Cpanic=abort', root / FIXTURE / 'clock.rs', '-o', body])
        linker = args.cc
    else:
        body = target / 'stock.o'
        command([args.cxx, *FLAGS, '-std=c++20', '-c', root / FIXTURE / 'clock.cpp', '-o', body])
        linker = args.cxx
    return {kind: (body, 'run_' + kind, linker) for kind in KINDS}


def build(args, root, role):
    directory = args.cache / 'products' / Path(args.cc).name
    if args.state_issuer and role in ('stock', 'single', 'field'):
        directory = directory / ('state-' + args.state_issuer)
    target = directory / role
    marker = target / 'build.json'
    compiler = None if role in ('cpp', 'rust') else issuer(args, role)
    config = dict(role=role, compiler=str(compiler or ''), control_sources=str(root), cc=args.cc,
                  cxx=args.cxx if role == 'cpp' else None, rustc=args.rustc if role == 'rust' else None,
                  checked_source=source_pin(role))
    with issuer_lock(target):
        if args.fresh or not marker.is_file() or json.loads(marker.read_text()) != config:
            target.mkdir(parents=True, exist_ok=True)
            marker.unlink(missing_ok=True)
            bodies = stock(args, root, role, target) if role in ('rust', 'cpp') else checked(args, role, target)
            for kind, (body, symbol, linker) in bodies.items():
                driver = target / (kind + '-driver.o')
                command([args.cc, *CFLAGS, '-DKERNEL=' + symbol, '-c', root / 'core/bench/owned-vector/driver.c', '-o', driver])
                for layout, objects in zip(LAYOUTS, ((driver, body), (body, driver))):
                    command([linker, '-Wl,-u,' + symbol, *objects, '-pthread', '-lm', '-ldl',
                             '-o', target / (kind + '-' + layout)])
            marker.write_text(json.dumps(config, indent=2) + '\n')
    return target
