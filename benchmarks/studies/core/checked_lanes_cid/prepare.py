"""Link the real DefraDB Rust76 parent-block caller against a selected hash provider."""
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess

from benchmarks.source_patches import apply_patch
from benchmarks.studies.core.checked_lanes.issuers import prepare
from benchmarks.studies.defradb.common import PIN, rust_repo
from benchmarks.toolchain_sources import archive, issuer_lock, public_bytes

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PORT = 'ports/defradb/block_sha256'
PORT_PIN = 'b5df8260c36f9208b1617c1a51c9fc84aace0bed'


def options(p):
    p.add_argument('--repo', type=Path, default=ROOT)
    p.add_argument('--cache', type=Path, default=ROOT / '.research-cache/benchmarks/checked-lanes')
    p.add_argument('--rust-repo', type=Path)
    p.add_argument('--cargo', default='cargo')
    p.add_argument('--rustc', default=os.environ.get('RUSTC'))
    p.add_argument('--cargo-home', type=Path)
    p.add_argument('--cargo-jobs', type=int, default=4)
    p.add_argument('--offline', action='store_true', help='reuse an already complete Cargo cache')
    p.add_argument('--sdk', action='append', default=[], metavar='ROLE=CORE_DIR')
    p.add_argument('--lake', default='lake')


def resolve(args):
    args.cache = args.cache.resolve()
    args.sdk = {role: Path(path).resolve() for role, path in (value.split('=', 1) for value in args.sdk)}


def recipes():
    with lzma.open(HERE / 'issuer-sources.json.xz', 'rt') as source:
        return json.load(source)


def port_inputs(repo, directory, unified):
    revision = 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd' if unified else PORT_PIN
    paths = ('digest.vive', 'parent.cbor', 'digest.rs', 'upstream.patch')
    requests = {name: (revision, PORT + '/' + name) for name in paths}
    requests['../sha256/sha256.vive'] = (revision, 'ports/defradb/sha256/sha256.vive')
    for name, data in public_bytes(repo, requests).items():
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


def source(args, stock):
    base = args.cache / 'cid' / 'source' / ('stock' if stock else 'checked')
    with issuer_lock(base):
        stamp = base / 'source-revision'
        if not stamp.is_file():
            base.mkdir(parents=True, exist_ok=True)
            archive(rust_repo(args), PIN, [], base)
            inputs = base / 'bench-inputs/block_sha256'
            port_inputs(args.repo, inputs, False)
            crate = base / 'crates/defra-core'
            (crate / 'examples').mkdir(exist_ok=True)
            (crate / 'tests/data').mkdir(parents=True, exist_ok=True)
            shutil.copyfile(inputs / 'parent.cbor', crate / 'tests/data/vive_block_sha256_parent.cbor')
            shutil.copyfile(inputs / 'digest.rs', crate / 'tests/vive_block_sha256_canonical.rs')
            if not stock:
                apply_patch(base, inputs / 'upstream.patch')
            stamp.write_text(PIN + '\n')
        for example in ('cid_measure.rs', 'cid_clock.rs'):
            path = base / 'crates/defra-core/examples' / example
            if not path.is_file():
                shutil.copyfile(HERE / example, path)
    return base


def provider(args, role, cc):
    directory = args.cache / 'cid' / 'objects' / role / cc
    obj = directory / 'provider.o'
    with issuer_lock(directory):
        if not obj.is_file():
            directory.mkdir(parents=True, exist_ok=True)
            if role == 'cpp':
                case = ROOT / 'benchmarks/cases/ports/defradb/db_block_sha256'
                header = case.parent / 'db_cbor_head'
                cpp = directory / 'block.o'
                support = directory / 'sha.o'
                subprocess.run(['clang++-18', '-std=c++17', '-O3', '-fPIC', '-I', header,
                                '-Dcpp_db_block_sha256=vive_block_sha256', '-c', case / 'baseline.cpp', '-o', cpp], check=True)
                sha_header = 'vive_sha256_block.h'
                reference = {'sha': ('c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd', 'core/runtime/' + sha_header)}
                (directory / sha_header).write_bytes(public_bytes(args.repo, reference)['sha'])
                subprocess.run(['clang-18', '-std=c11', '-O3', '-fPIC', '-I', directory, '-c',
                                case / 'sha_support.c', '-o', support], check=True)
                subprocess.run(['ld', '-r', cpp, support, '-o', obj], check=True)
            else:
                core = args.sdk.get(role) or prepare(args.repo, args.cache, role, lake=args.lake, recipes=recipes())
                inputs = directory / 'ports/block_sha256'
                port_inputs(args.repo, inputs, role == 'after')
                unit = directory / 'provider.c'
                with unit.open('wb') as out:
                    subprocess.run([core / '.lake/build/bin/nativeC', 'export', inputs / 'digest.vive',
                                    'block_sha256', 'vive_block_sha256'], cwd=core, stdout=out, check=True)
                subprocess.run([cc, '-std=c11', '-O3', '-fPIC', '-I', core / 'runtime', '-c', unit, '-o', obj], check=True)
    return obj


def cargo_binary(args, checkout, out, target, name, objects, env):
    argv = [args.cargo, 'rustc', '--locked', '--release', '-j', str(args.cargo_jobs), '-p', 'defra-core']
    if args.offline:
        argv.append('--offline')
    argv.extend(['--' + target, name, '--message-format=json', '--'])
    link_map = ['-C', 'link-arg=-Wl,-Map,' + str(out / (name + '.map'))]
    if name == 'cid_clock':
        argv.extend(link_map)
    for obj in objects:
        argv.extend(['-C', 'link-arg=' + str(obj)])
    if name != 'cid_clock':
        argv.extend(link_map)
    with (out / (name + '-cargo.jsonl')).open('w') as log:
        subprocess.run(argv, cwd=checkout, env=env, stdout=log, check=True)
    messages = [json.loads(line) for line in (out / (name + '-cargo.jsonl')).read_text().splitlines()]
    executable = next(Path(event['executable']) for event in messages
                      if event.get('executable') and event.get('target', {}).get('name') == name)
    shutil.copy2(executable, out / name)


def build(args, role, cc, *, example='cid_measure'):
    out = args.cache / 'cid' / 'programs' / role / cc
    with issuer_lock(out):
        receipt = out / ('build.json' if example == 'cid_measure' else 'clock-build.json')
        if not receipt.is_file():
            out.mkdir(parents=True, exist_ok=True)
            checkout = source(args, role == 'rust')
            support = 'instrument' if example == 'cid_measure' else 'timestamps'
            instrument = out / (support + '.o')
            flags = ['-std=c11'] if support == 'timestamps' else []
            subprocess.run(['/usr/bin/cc', *flags, '-O2', '-c', HERE / (support + '.c'), '-o', instrument], check=True)
            objects = [] if role == 'rust' else [provider(args, role, cc)]
            # Cargo's local package identity survives the one-method source substitution.
            target = 'cargo-target-stock' if role == 'rust' else 'cargo-target'
            env = dict(os.environ, CARGO_TARGET_DIR=str(args.cache / 'cid' / target))
            if args.rustc:
                env['RUSTC'] = args.rustc
            if args.cargo_home:
                env['CARGO_HOME'] = str(args.cargo_home)
            # Cargo's example path is shared across link arguments. Copy each selected image under the same lock.
            with issuer_lock(Path(env['CARGO_TARGET_DIR'])):
                cargo_binary(args, checkout, out, 'example', example, [instrument, *objects], env)
                if not (out / 'vive_block_sha256_canonical').is_file():
                    cargo_binary(args, checkout, out, 'test', 'vive_block_sha256_canonical', objects, env)
            result = subprocess.check_output([out / 'vive_block_sha256_canonical', '--exact',
                                              'hashes_the_canonical_parent_block'], text=True)
            if '1 passed' not in result:
                raise RuntimeError(result)
            receipt.write_text(json.dumps({'upstream': PIN, 'provider': role, 'cc': cc,
                'rustc': subprocess.check_output([env.get('RUSTC', 'rustc'), '--version'], text=True).strip(),
                'canonical_block_test': result.strip()}, indent=2) + '\n')
    return out / example
