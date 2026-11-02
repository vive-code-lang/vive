"""Restore the original compiler and the two actual N64 source forms from public Git inputs."""
import io
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FFMPEG = ROOT / 'benchmarks/studies/ffmpeg'
sys.path[:0] = [str(ROOT), str(FFMPEG)]
from benchmarks.studies.ffmpeg.prepare import stage_snapshot
from reservation_products import studies
from reservation_products.prepare import issuer_lock, source_patches

PARENT = '1ff4112a6fe0412c58d6c8634db397f5e8f472b7'
CANDIDATE = 'f744557e516a3ba40911775641bc1200f876ddf9'
PINS = {'parent': PARENT, 'candidate': CANDIDATE, 'before': 'b5df8260c', 'after': 'c6014b6e7'}
N64 = 'ports/ffmpeg/adpcm/extra_channel.vive'
PROCEDURE = 'adpcm_decode_channel_with_extra'
CASES = {'unrolled': (N64, PROCEDURE), 'factored': (N64, PROCEDURE),
         'http': ('ports/defradb/natural_http/request.vive', 'natural_http_request'),
         'cbor': ('ports/defradb/genesis_block/composite.vive', 'genesis_composite'),
         'resource': ('core/bench/resource/fault-stack/frame-occupancy.vive', 'call_transfer'),
         'http-header': ('ports/defradb/natural_http/response.vive', 'natural_http_response_header'),
         'http-response': ('ports/defradb/natural_http/response.vive', 'natural_http_response')}


def archive(repo, pin, paths, destination):
    data = subprocess.check_output(['git', '-C', repo, 'archive', pin, '--', *paths])
    with tarfile.open(fileobj=io.BytesIO(data)) as files:
        files.extractall(destination, filter='data')


def tree(repo, cache, storage):
    target = cache / ('source-storage' if storage else 'source-unified')
    with issuer_lock(target):
        if target.is_dir():
            return target
        with tempfile.TemporaryDirectory(dir=cache) as scratch:
            out = Path(scratch) / 'inputs'
            out.mkdir()
            study = studies()['n64-vadpcm']
            record = study.manifest['sources']['cached']
            adpcm = stage_snapshot(repo, Path(scratch), 'cached', record['base'], record,
                                   with_ffmpeg=False, patches=source_patches(study.directory, record))
            for name in ('unrolled', 'factored'):
                source = out / name
                shutil.copytree(adpcm, source)
                subprocess.run(['git', 'apply', '--whitespace=nowarn', HERE / (name + '.patch')], cwd=source,
                               env={**os.environ, 'GIT_CEILING_DIRECTORIES': str(source.parent)}, check=True)
            names = subprocess.check_output(['git', '-C', repo, 'ls-tree', '-r', '--name-only', PARENT], text=True).splitlines()
            inputs = [p for p in names if p.endswith('.vive') and p.startswith(('ports/', 'core/'))]
            archive(repo, PARENT, inputs, out / 'public')
            if not storage:
                for src in out.rglob('*.vive'):
                    text = src.read_text()
                    if 'import storage\n' in text:
                        src.write_text(re.sub(r'(?m)^import storage[ \t]*\n', '', text))
            out.rename(target)
    return target


def prepare_core(repo, cache, pin):
    target = cache / 'issuers' / pin
    with issuer_lock(target):
        if not target.is_dir():
            top = subprocess.check_output(['git', '-C', repo, 'ls-tree', '--name-only', pin + ':core'], text=True).splitlines()
            paths = ['core/' + n for n in top if n.endswith(('.lean', '.toml', '.json')) or n in ('Vive','runtime','std','lean-toolchain')]
            with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
                source = Path(scratch) / 'source'; source.mkdir()
                archive(repo, pin, paths, source)
                revision = subprocess.check_output(['git', '-C', repo, 'rev-parse', pin], text=True)
                (source / 'revision').write_text(revision)
                source.rename(target)
    return target / 'core'


def arguments(parser):
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--cache', type=Path, default=Path(os.environ.get('VIVE_BENCH_CACHE', '/tmp/vive-bench-cache')))
    parser.add_argument('--parent-core', type=Path)
    parser.add_argument('--candidate-core', type=Path)
    parser.add_argument('--before-core', type=Path)
    parser.add_argument('--core', type=Path, help='comparison compiler after unification')
    parser.add_argument('--parent-native-c', type=Path, help='reuse a built nativeC for the historical parent')
    parser.add_argument('--candidate-native-c', type=Path, help='reuse a built nativeC for the historical candidate')
    parser.add_argument('--unification', action='store_true', help='also restore and compare the pinned unification issuers')
    parser.add_argument('--cc', default='clang-18')
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--check-only', action='store_true')
    parser.add_argument('--report', type=Path)
    parser.add_argument('--artifacts', type=Path)


def selections(args):
    cache = args.cache.resolve() / 'literal-loop-calls'
    cache.mkdir(parents=True, exist_ok=True)
    chosen = {}
    supplied = {'parent': args.parent_core, 'candidate': args.candidate_core,
                'before': args.before_core, 'after': args.core}
    for name, pin in PINS.items():
        if name in ('before','after') and not (supplied[name] or args.unification):
            continue
        core = supplied[name].resolve() if supplied[name] else prepare_core(args.repo.resolve(), cache, pin)
        binary = getattr(args, name + '_native_c', None) or core / '.lake/build/bin/nativeC'
        if not binary.is_file():
            with issuer_lock(core.parent / 'native-build'):
                if not binary.is_file():
                    subprocess.run(['lake','build','nativeC'], cwd=core, check=True)
        storage = 'import storage' in (core / 'std/bit_reader_le.vive').read_text().splitlines()
        inputs = tree(args.repo.resolve(), cache, storage)
        std = inputs / 'public/core/std' if name in ('parent','candidate') else core / 'std'
        marker = core.parent / 'revision'
        revision = marker.read_text().strip() if marker.is_file() else subprocess.check_output(['git','-C',core,'rev-parse','HEAD'],text=True).strip()
        chosen[name] = dict(core=core, binary=binary.resolve(), inputs=inputs, std=std, revision=revision)
    return chosen


def invocation(issuer, case):
    filename, root = CASES[case]
    src = issuer['inputs'] / (case if case in ('unrolled','factored') else 'public') / filename
    flags = ['--trust-foreign-module', src.with_name('thp.vive')] if case in ('unrolled','factored') else []
    return [issuer['binary'], 'export', src, root, 'vive_' + root, *flags]
