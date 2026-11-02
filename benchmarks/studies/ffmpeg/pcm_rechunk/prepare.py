#!/usr/bin/env python3
"""Build the registered stock and checked PCM rechunk filters from public Git revisions."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.ffmpeg.format_history.prepare import extract
from benchmarks.studies.ffmpeg.prepare import stage_snapshot

SOURCE = json.loads((HERE / 'sources/provider.json').read_text())
PROVIDER = SOURCE['revision']
FFMPEG = '239f2c733de417201d7ad3b3b8b0d9b63285b2b1'
PORT = Path('ports/ffmpeg/bsf/pcm_rechunk')
COMPILER = ['LICENSE', 'NOTICE', 'core/Vive', 'core/Vive.lean', 'core/NativeMain.lean',
            'core/lakefile.toml', 'core/lake-manifest.json', 'core/lean-toolchain',
            'core/runtime', 'core/std']


def stage(repo, dest, revision, paths):
    if (dest / 'revision').is_file() and (dest / 'revision').read_text().strip() == revision:
        return dest
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as temp:
        tree = Path(temp) / 'source'
        tree.mkdir()
        extract(repo, revision, paths, tree)
        (tree / 'revision').write_text(revision + '\n')
        tree.rename(dest)
    return dest


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache', type=Path, required=True)
    p.add_argument('--archive', type=Path, help='FFmpeg n8.1.1 Git archive')
    p.add_argument('--sources-only', action='store_true', help='prepare the provider and compiler sources without building')
    p.add_argument('--repo', type=Path, default=ROOT)
    p.add_argument('--core', type=Path, help='use a prepared Core tree instead of the original issuer')
    p.add_argument('--native-c', type=Path, help='nativeC executable for the supplied Core tree')
    p.add_argument('--cc', default='clang')
    p.add_argument('--lake', default='lake', help='Lake from the original Lean 4.19.0 toolchain')
    p.add_argument('-j', '--jobs', type=int, default=8, help='total parallel FFmpeg make jobs')
    a = p.parse_args()
    if not a.sources_only and not a.archive:
        p.error('--archive is required to build the FFmpeg products')
    cache = a.cache.resolve()
    start = perf_counter()
    sources = cache / 'historical/sources'
    source = stage_snapshot(a.repo, sources, 'pcm-rechunk', SOURCE['base'], SOURCE,
                            HERE / 'sources/provider.patch', with_ffmpeg=False)
    if a.core:
        core = a.core.resolve()
    else:
        subprocess.run([sys.executable, HERE.parent / 'packet_products/build.py', 'stage',
                        'h264-external-compiler', '--repo', a.repo, '--sources', sources], check=True)
        core = sources / 'h264-external-compiler/core'
    if a.sources_only:
        print(json.dumps({'provider': str(source), 'core': str(core)}, indent=2))
        return
    archive = a.archive.resolve()
    native = a.native_c.resolve() if a.native_c else core / '.lake/build/bin/nativeC'
    if not native.is_file():
        subprocess.run([a.lake, 'build', 'nativeC'], cwd=core, check=True)
    prepared = perf_counter()
    target = cache / 'historical/pcm-rechunk'
    target.mkdir(parents=True, exist_ok=True)

    def build(arm):
        clock = perf_counter()
        with (target / (arm + '-build.log')).open('w') as log:
            subprocess.run([sys.executable, source / PORT / 'build.py', arm,
                            '--out', target, '--archive', archive, '--core', core,
                            '--native', native, '--cc', a.cc, '-j', str(max(1, a.jobs // 2))],
                           stdout=log, stderr=subprocess.STDOUT, check=True)
        return arm, perf_counter() - clock

    with ThreadPoolExecutor(max_workers=2) as pool:
        seconds = dict(pool.map(build, ('stock', 'vive')))
    expected = set(SOURCE['registered_imports'])
    imports = {}
    for arm in seconds:
        obj = target / arm / 'libavcodec/bsf/pcm_rechunk.o'
        symbols = subprocess.check_output(['nm', '-u', obj], text=True)
        imports[arm] = sorted(line.split()[-1] for line in symbols.splitlines()
                              if line.split()[-1].startswith('vive_rechunk_'))
    if imports['stock'] or set(imports['vive']) != expected:
        raise ValueError(f'registered AVBSF provider imports differ: {imports}')
    marker = core.parent / 'revision'
    compiler_revision = (marker.read_text().strip() if marker.is_file() else
                         subprocess.check_output(['git', '-C', core, 'rev-parse', 'HEAD'], text=True).strip())
    receipt = {'ffmpeg_revision': FFMPEG, 'provider_revision': PROVIDER,
               'compiler_revision': compiler_revision, 'registered_imports': imports,
               'cc': subprocess.check_output([a.cc, '--version'], text=True).splitlines()[0],
               'compiler_and_source_setup_seconds': prepared - start,
               'build_seconds_by_arm': seconds, 'total_setup_seconds': perf_counter() - start}
    (target / 'setup.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
