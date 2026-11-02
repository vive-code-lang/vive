#!/usr/bin/env python3
"""Build the protected foreign worker products and execute their owning and symbol-collision callers."""
import argparse
import filecmp
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.compiler_exports import copy_control
from benchmarks.studies.core.compiler_exports.sources import Request, git_source, issuer_revision, materialize
from benchmarks.studies.core.resources.issuer import elf

SYMBOLS = ('a0', 'a1', 'p0', 'vv_foreign_arg0', 'vv_foreign_out1', 'vv_foreign_status',
           'vv_foreign__arg0', 'b0', 'astatus', 'bout1', 'aout0', 'aenv')


def restore_tools(repo, out):
    files = ['ports/ffmpeg/wavpack/format/build.py', 'ports/ffmpeg/upstream/build.py',
             'ports/ffmpeg/avutil/local_exports.py', 'ports/ffmpeg/native_exports.py',
             'ports/ffmpeg/wavpack/decoder/build.py', 'ports/ffmpeg/pcm/codec/build.py',
             'ports/ffmpeg/pcm/build.py', 'ports/ffmpeg/reference.py', 'ports/ffmpeg/wavpack/format/wv_file_exports.h']
    for pin, paths in [('0e829a508', files), ('11e8149b', ['core/bench/foreign/owned-buffer'])]:
        data = subprocess.check_output(['git', '-C', repo, 'archive', pin, '--', *paths])
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            archive.extractall(out, filter='data')
    sys.path.insert(0, str(out / 'ports/ffmpeg'))
    format_archive = runpy.run_path(str(out / files[0]))['format_archive']
    owned = out / 'core/bench/foreign/owned-buffer'
    return format_archive, owned, runpy.run_path(str(owned / 'check.py'))


def compile_unit(core, cc, dest, source, procedure, symbol, trusted=()):
    dest.mkdir(parents=True)
    unit = dest / 'checked.c'
    grants = [arg for module in trusted for arg in ('--trust-foreign-module', module)]
    with unit.open('wb') as output:
        subprocess.run([core / '.lake/build/bin/nativeC', 'export', source, procedure, symbol, *grants],
                       stdout=output, check=True)
    subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-c', '-I', core / 'runtime', unit,
                    '-o', dest / 'checked.o'], check=True)


def check_owned(core, cc, directory, fixtures, matrix, full):
    host = directory / 'owned'
    subprocess.run([cc, '-std=c11', '-O2', '-I', core / 'runtime', '-I', directory, fixtures / 'host.c',
                    '-pthread', '-o', host], check=True)
    histories = matrix['matrix']()
    if not full:
        histories = histories[::11]
    tape = ''.join(' '.join(map(str, h)) + '\n' for h in histories)
    result = subprocess.check_output([host], input=tape, text=True)
    lines = result.splitlines()
    if len(lines) != len(histories):
        raise ValueError(f'owned caller returned {len(lines)} of {len(histories)} histories')
    for history, line in zip(histories, lines):
        values = list(map(int, line.split()))
        mode, generation, _, _, width, error, pending, stale, deny = history
        if values[:7] != [mode, generation, width, error, pending, stale, deny] or values[7:-12] != matrix['expected'](*history):
            raise ValueError((history, values))
    (directory.parent.parent / 'owned-witness.tsv').write_text(result)
    return len(lines)


def check_collisions(core, cc, sources, products, storage, full):
    names = SYMBOLS if full else ('a0', 'b0', 'aenv')
    for name in names:
        directory = products / ('collision-' + name)
        source = sources / ('collision-' + name + '.vive')
        source.write_text(('import storage\n' if storage else '') +
            f'private foreign trusted nounwind proc provide c {name} in x:word result?:word ok = result err =\n\n'
            'proc probe in x:word answer?:word ok = answer err =\n  call provide x answer ?\n  return ok\nend\n')
        compile_unit(core, cc, directory, source, 'probe', 'vive_public_probe', (source,))
        image = directory / 'host'
        subprocess.run([cc, '-std=c11', '-O2', '-DPROVIDER=' + name, '-I', core / 'runtime', '-I', directory,
                        HERE / 'collision_host.c', '-o', image], check=True)
        subprocess.run([image], check=True)
    return len(names) * 64


def build_products(arm, core, out, args, format_archive, owned, matrix):
    sources = out / 'sources'
    product = out / 'products'
    product.mkdir(parents=True)
    storage = 'import storage' in (core / 'std/bit_reader_le.vive').read_text().splitlines()
    os.environ['VIVE_STDLIB'] = str(core / 'std')
    wv = 'ports/ffmpeg/wavpack/format/'
    source = materialize(args.repo, sources, Request('wv-open', wv + 'input.vive', 'wv_file_open', 'foreign-source'), storage)
    materialize(args.repo, sources, Request('wv-block', wv + 'header.vive', 'wv_file_block', 'foreign-source'), storage)
    format_archive(product / 'wavpack', core / '.lake/build/bin/nativeC', args.cc, core / 'runtime', source.parent)
    for name, spec in [('html', Request('html', 'ports/ffmpeg/html_subtitles/convert.vive', 'html_convert', 'foreign-source', 'vive_html_convert')),
                       ('cid', Request('cid', 'ports/defradb/cid_parse/decode.vive', 'decode', '11e8149b', 'vive_cid_parse')),
                       ('owned', Request('owned', 'core/bench/foreign/owned-buffer/read.vive', 'probe', '11e8149b', 'vive_owned_provider'))]:
        source = materialize(args.repo, sources, spec, storage)
        trusted = {'html': (source, source.with_name('font.vive')), 'cid': (), 'owned': (source,)}[name]
        compile_unit(core, args.cc, product / name, source, spec.procedure, spec.symbol, trusted)
    if not (core / 'runtime/values.h').is_file():
        # This published host differs only in the name of the Core runtime header.
        installed = out / 'owned-caller'
        installed.mkdir()
        for name in ('host.c', 'provider.c'):
            shutil.copyfile(owned / name, installed / name)
        (installed / 'provider.h').write_text(git_source(args.repo, 'c6014b6e7', 'core/bench/foreign/owned-buffer/provider.h'))
        owned = installed
    observed = check_owned(core, args.cc, product / 'owned', owned, matrix, args.full)
    collisions = check_collisions(core, args.cc, sources, product, storage, args.full)
    files = {str(p.relative_to(product)): p for p in product.rglob('*')
             if p.is_file() and (p.suffix in ('.c', '.h', '.o', '.a') or p.name in ('host', 'owned'))}
    sizes = {name: elf(p) if p.suffix == '.o' or p.name in ('host', 'owned') else {'file_bytes': p.stat().st_size}
             for name, p in files.items()}
    return files, dict(arm=arm, issuer=issuer_revision(core), owned_histories=observed, collision_calls=collisions, artifacts=sizes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--core', type=Path, default=ROOT / 'core')
    parser.add_argument('--before-core', type=Path)
    parser.add_argument('--stock-core', type=Path)
    parser.add_argument('--trial-core', type=Path)
    parser.add_argument('--cc', default='clang-18')
    parser.add_argument('--copy-control', action='store_true', help='compare the frozen checked copy guard and native packet-prefix controls')
    parser.add_argument('--cxx', default='clang++-18')
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--report', type=Path)
    parser.add_argument('--artifacts', type=Path)
    args = parser.parse_args()
    if args.copy_control and not args.before_core:
        parser.error('--copy-control requires --before-core')
    with tempfile.TemporaryDirectory(prefix='vive-foreign-products-') as scratch:
        out = (args.artifacts or Path(scratch)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        fixtures = out / 'fixtures'
        fixtures.mkdir()
        helpers = restore_tools(args.repo, fixtures)
        observations, files, comparisons = [], {}, []
        for arm, core in [('stock', args.stock_core), ('trial', args.trial_core), ('before', args.before_core), ('after', args.core)]:
            if core:
                files[arm], observed = build_products(arm, core.resolve(), out / arm, args, *helpers)
                observations.append(observed)
        for left, right in [('stock', 'trial'), ('before', 'after')]:
            if left in files and right in files:
                common = sorted(set(files[left]) & set(files[right]))
                comparisons.append(dict(left=left, right=right, common_artifacts=len(common),
                    equal=[name for name in common if filecmp.cmp(files[left][name], files[right][name], shallow=False)]))
        cc_version = subprocess.check_output([args.cc, '--version'], text=True).splitlines()[0]
        report = dict(study='core-foreign-worker-products', compiler=cc_version, arms=observations, equality=comparisons)
        if args.copy_control:
            report['copy_control'] = copy_control.measure(out, args.before_core.resolve(), args.core.resolve(),
                                                        out / 'copy-control', args.cc, args.cxx, args.rustc)
        text = json.dumps(report, indent=2) + '\n'
        if args.report:
            args.report.write_text(text)
        else:
            print(text, end='')

if __name__ == '__main__':
    main()
