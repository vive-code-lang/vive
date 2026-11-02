"""Compile the original scoped-word and owning cached-key sort actors."""
import gzip
import json
import os
from pathlib import Path
import subprocess
import tempfile
from benchmarks.studies.stdlib.owning_sort import issue_words
from benchmarks.studies.stdlib.typed_rank_clock.prepare import stage as stage_relative_issuer
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_recipe

HERE = Path(__file__).resolve().parent
RECIPES = json.loads(gzip.decompress((HERE / 'source-recipes.json.gz').read_bytes()))
FIXTURE = Path('core/bench/slice-bound-sort')
BEFORE = 'b5df8260c36f9208b1617c1a51c9fc84aace0bed'
AFTER = 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'
BASE = '0bcd3f20bb668f70cc893ef7837fb6d7bb7e0e29'
PUBLIC = 'a2a2968bcceec2dce3909c45eb9e45d73ebc0c62'
RELATIVE = '8b00df7c34eda3cbe19067b8fbab1c6b556d1170'
INTEGRATED = '8cb65a788aa7578ab5f64380bd519999200d35c7'
FINAL = '10305f0e9f65b4026a4a77e32b209a96cbe84926'
FLAGS = ['-O3', '-march=x86-64-v3']
CFLAGS = ['-std=c11', *FLAGS]


def execute(argv, **kwargs):
    command = list(map(str, argv))
    result = subprocess.run(command, capture_output=True, text=True, **kwargs)
    if result.returncode:
        raise RuntimeError(f"{' '.join(command)}\n{result.stderr or result.stdout}")
    return result.stdout


def source(args, name, unified):
    suffix = '-unified' if unified else ''
    target = args.cache / 'source' / (name.replace('/', '-') + suffix)
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as temp:
                view = Path(temp) / 'view'
                restore_recipe(args.repo, RECIPES[name], view)
                if name.startswith('word/'):
                    (view / FIXTURE / 'timed.vive').write_bytes((HERE / 'timed-word.vive').read_bytes())
                if unified:
                    for item in view.rglob('*.vive'):
                        item.write_text(item.read_text().replace('import storage\n', ''))
                view.rename(target)
    return target


def sdk(args, pin, owning):
    selected = args.sdk.get(pin) or {BEFORE: args.before_core, AFTER: args.core}.get(pin)
    if selected:
        core = selected.resolve()
    elif pin == RELATIVE:
        core = stage_relative_issuer(args.repo, args.issuer_cache / 'typed-rank') / 'normal/core'
    else:
        core = prepare_core(args.repo, args.issuer_cache, pin)
    tool = 'nativeOwn' if owning else 'nativeC'
    if owning and not (core / 'tools/host_owned/render_rust.py').is_file():
        archive(args.repo, pin, ['core/tools/host_owned'], core.parent)
    if not (core / '.lake/build/bin' / tool).is_file():
        with issuer_lock(core.parent / ('sort-marks-' + tool)):
            subprocess.run(['lake', 'build', tool], cwd=core, check=True)
    return core


def source_role(panel, role):
    return {'previous-generic': 'generic/previous-generic', 'previous-word': 'generic/previous-word'}.get(role, panel['source'])


def issuer_role(panel, role):
    return {'historical': panel['issuer'], 'previous-generic': PUBLIC, 'previous-word': panel.get('previous_word_issuer'),
            'before': BEFORE, 'after': AFTER}.get(role)


def word_actor(args, panel, role, direction, target):
    origin = panel['source']
    view = source(args, origin, role == 'after')
    fixture = view / FIXTURE
    host = fixture / 'word_host.c'
    executable = target / 'sort'
    descending = direction == 'descending'
    if role == 'rust':
        lib = target / 'stock.a'
        execute([args.rustc, '--edition=2021', '--crate-type=staticlib', '-Copt-level=3',
                 '-Ctarget-cpu=x86-64-v3', '-Cpanic=abort', '--cfg', 'sort_window',
                 *(['--cfg', 'descending'] if descending else []),
                 fixture / 'stock.rs', '-o', lib])
        execute([args.cc, *CFLAGS, '-DPROFILE', host, lib, '-lm', '-ldl', '-pthread', '-o', executable])
    elif role == 'cpp':
        obj = target / 'stock.o'
        execute([args.cxx, '-std=c++20', *FLAGS, *(['-DSORT_DESCENDING'] if descending else []),
                 '-c', HERE.parent / 'scoped_sort/stock.cpp', '-o', obj])
        main = target / 'host.o'
        execute([args.cc, *CFLAGS, '-DPROFILE', '-c', host, '-o', main])
        execute([args.cxx, main, obj, '-o', executable])
    else:
        pin = issuer_role(panel, role)
        core = sdk(args, pin, False)
        measured = fixture / 'timed.vive'
        unit = target / 'unit.c'
        unit.write_text(execute([core / '.lake/build/bin/nativeC', 'export', measured, 'words_' + direction, 'vive_sort_case',
                                 '--trust-foreign-module', measured],
                                cwd=core))
        execute([args.cc, *CFLAGS, '-DPROFILE', '-I', core / 'runtime', unit, host, '-o', executable])
    return executable


def owning_actor(args, panel, role, target):
    program = source_role(panel, role)
    view = source(args, program, role == 'after')
    fixture = view / FIXTURE
    control = source(args, 'generic/final', False) / FIXTURE
    driver = target / 'driver.o'
    meter = target / 'meter.o'
    execute([args.cc, *CFLAGS, '-c', control / 'clock_host.c', '-o', driver])
    execute([args.cc, *CFLAGS, '-c', HERE / 'region.c', '-o', meter])
    libraries = []
    if role == 'cpp':
        linker = args.cxx
        body = target / 'clang.o'
        execute([args.cxx, '-std=c++20', *FLAGS, '-c', control / 'cached_clock.cpp', '-o', body])
    else:
        linker = args.cc
        body = target / 'body.a'
        flags, env = [], os.environ.copy()
        if role != 'rust':
            pin = issuer_role(panel, role)
            product = issue_words(sdk(args, pin, True), fixture, view / 'core/std', target, args.cc)
            env['VIVE_HOST_OWNED_API'] = str(product.rust_api)
            flags = ['--cfg', 'vive_clock']
            libraries.append(product.archive)
        execute([args.rustc, '--edition=2024', '-O', '-Ctarget-cpu=x86-64-v3', '--crate-type=staticlib',
                 *flags, control / 'cached_clock.rs', '-o', body], env=env)
    executable = target / 'sort'
    runtime = [] if role == 'cpp' else ['-lm', '-ldl', '-pthread']
    execute([linker, *FLAGS, driver, body, *libraries, meter, *runtime,
             '-Wl,--wrap=sort_clock_begin', '-Wl,--wrap=sort_clock_end', '-o', executable])
    return executable


def actor(args, panel, role, direction=None):
    name = panel['name'] if role not in ('rust', 'cpp') else panel['family']
    if panel['family'] == 'owning' and role.startswith('previous-'):
        name = 'owning-predecessor'
    parts = [args.cache, 'products', name, role]
    if direction:
        parts.append(direction)
    target = Path(*parts)
    pin = issuer_role(panel, role)
    supplied = args.sdk.get(pin) or {BEFORE: args.before_core, AFTER: args.core}.get(pin)
    program = source_role(panel, role)
    if role in ('rust', 'cpp'):
        program = 'generic/final' if panel['family'] == 'owning' else 'word/median'
    tools = ['clang']
    if role == 'cpp':
        tools.append('clang++')
    elif role == 'rust' or panel['family'] == 'owning':
        tools.append('rustc')
    build = dict(source=RECIPES[program]['revision'], issuer=pin, supplied_core=str(supplied or ''),
                 tools={t: args.tools[t] for t in tools}, clang_flags=CFLAGS, direction=direction)
    if panel['family'] == 'owning' and role == 'cpp':
        build['link_libraries'] = 'Clang++ driver defaults'
    with issuer_lock(target):
        binary = target / 'sort'
        metadata = target / 'build.json'
        if args.fresh or not binary.is_file() or not metadata.is_file() or json.loads(metadata.read_text()) != build:
            target.mkdir(parents=True, exist_ok=True)
            if panel['family'] == 'word':
                word_actor(args, panel, role, direction, target)
            else:
                owning_actor(args, panel, role, target)
            metadata.write_text(json.dumps(build, indent=2) + '\n')
    return binary
