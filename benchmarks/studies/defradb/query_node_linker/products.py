"""Build the actual Rust76 query nodes with checked native, scalar and linker-plugin policies."""
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(TOOLS))
from benchmarks.studies.defradb.fifo_build import git_archive
from benchmarks.toolchain_sources import issuer_lock

VIVE = '6ca5741a530398ca8a9eb0b1668fdb07a8c63f29'
DEFRADB = '76e33a06a85d4e5108a59f2aac92070df70e51de'
TRIPLE = 'x86_64-unknown-linux-gnu'
ARMS = ('scalar', 'ordinary', 'plugin-scalar', 'plugin-native', 'plugin-bitcode')
MODES = ('node', 'trace', 'audit', 'symbols')


def historical_module(file, name):
    spec = importlib.util.spec_from_file_location(name, file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def source_checkout(repo, cache):
    source = cache / 'source'
    with issuer_lock(source):
        if not (source/'ports/defradb/bench/query_policy/check.py').is_file():
            with TemporaryDirectory(prefix='source-', dir=cache) as tmp:
                staged = Path(tmp)/'tree'
                git_archive(repo, VIVE, staged, 'core', 'ports/defradb')
                staged.replace(source)
    return source


def tools(args, source):
    core = args.issuer_core or source/'core'
    bin_dir = core/'.lake/build/bin'
    if not all((bin_dir/name).is_file() for name in ('nativeC', 'nativeRust')):
        subprocess.run([args.lake, 'build', 'nativeC', 'nativeRust'], cwd=core, check=True,
                       env=os.environ | {'LEAN_NUM_THREADS':str(args.jobs)})
    return bin_dir


def materialize(args, source):
    base = args.cache/'node'
    if (base/'prepared').is_file():
        return base
    ports = source/'ports/defradb'
    original = historical_module(ports/'bench/query_policy/prepare.py', 'query_policy_prepare')
    binaries = tools(args, source)
    with TemporaryDirectory(prefix='query-nodes-', dir=args.cache) as tmp:
        staged = Path(tmp)/'node'
        scalar = staged/'scalar/source'
        scalar.mkdir(parents=True)
        git_archive(args.defradb, DEFRADB, scalar)
        original.reference_tests(scalar, ports)
        run = original.command_runner(staged)
        original.scalar_policy(scalar, ports, binaries/'nativeRust', run)
        examples = scalar/'crates/query/examples'
        examples.mkdir(exist_ok=True)
        shutil.copyfile(ports/'bench/query_policy/node.rs', examples/'vive_query_policy.rs')
        for name in ('plugin-scalar', 'ordinary'):
            shutil.copytree(scalar, staged/name/'source')
        ordinary = staged/'ordinary/source'
        original.native_policy(ordinary, ports, source/'core', binaries/'nativeC', args.cc, args.ar, run)
        for name in ('plugin-native', 'plugin-bitcode'):
            shutil.copytree(ordinary, staged/name/'source')
        native = staged/'plugin-bitcode/source/crates/query/vive-native'
        objects = []
        for unit in (native/'vive_limit_action.c', native/'vive_backward_next.c', source/'core/runtime/runtime.c'):
            obj = native/(unit.stem + '.o')
            run(args.cc, *original.NATIVE_FLAGS, '-flto=full', '-I', source/'core/runtime',
                '-c', unit, '-o', obj, cwd=native)
            objects.append(obj)
        run(args.ar, 'rcs', native/'libvive_query.a', *objects, cwd=native)
        (staged/'prepared').write_text(VIVE+'\n'+DEFRADB+'\n')
        staged.replace(base)
    return base

def build_arm(args, base, arm, cargo_jobs, modes=MODES):
    directory = base / arm
    if all((directory/mode).is_file() for mode in modes):
        return arm
    flags = ''
    if arm.startswith('plugin-'):
        linker = args.toolchain/'lib/rustlib'/TRIPLE/'bin/gcc-ld/ld.lld'
        flags = f'-Clinker-plugin-lto -Clto=fat -Cembed-bitcode=yes -Clinker={args.cc} -Clink-arg=-fuse-ld={linker}'
    env = {k:v for k,v in os.environ.items() if not k.startswith('CARGO_PROFILE_') and
           k not in ('RUSTC_WORKSPACE_WRAPPER','CARGO_ENCODED_RUSTFLAGS')}
    env.update(CARGO_BUILD_JOBS=str(cargo_jobs), CARGO_HOME=str(args.cargo_home), CARGO_NET_OFFLINE='true',
               CARGO_TARGET_DIR=str(directory/'target'), CC=str(args.cc), RUSTC=str(args.toolchain/'bin/rustc'),
               RUSTFLAGS=flags, RUSTC_WRAPPER='')
    for mode in modes:
        product = directory/mode
        if product.is_file():
            continue
        cmd = [args.toolchain/'bin/cargo', 'rustc', '--target', TRIPLE, '--locked', '--offline', '--release',
               '-p', 'query', '--example', 'vive_query_policy', '--message-format=json-render-diagnostics']
        if mode == 'symbols':
            cmd += ['--', '-Cstrip=none']
        elif mode != 'node':
            cmd += ['--', '--cfg', 'query_policy_'+mode]
        with (directory/(mode+'.build.jsonl')).open('w') as stdout, (directory/(mode+'.build.log')).open('w') as stderr:
            subprocess.run(cmd, cwd=directory/'source', env=env, stdout=stdout, stderr=stderr, check=True)
        built = directory/'target'/TRIPLE/'release/examples/vive_query_policy'
        shutil.copy2(built, product.with_suffix('.tmp'))
        product.with_suffix('.tmp').replace(product)
    return arm


def prepare(args, source):
    with issuer_lock(args.cache/'node'):
        base = materialize(args, source)
        lanes = min(2, args.jobs)
        with ThreadPoolExecutor(max_workers=lanes) as pool:
            list(pool.map(lambda arm: build_arm(args, base, arm, max(1,args.jobs//lanes)), ARMS))
        return base
