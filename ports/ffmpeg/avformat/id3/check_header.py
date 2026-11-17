"""Compare the shared ID3 header, trailer, AVIO and dictionary state with FFmpeg."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1]))
from avformat.id3.build import library
from upstream.registered_client import link_client, registered_object


def replacements(stock, work, native, runtime, cc):
    link, tree = work / 'link', work / 'source'
    archive = library(link, native, cc, runtime)
    files = [Path('libavformat/' + f) for f in ('id3v1.c', 'id3v2.c')]
    for rel in files:
        (tree / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(stock / 'src' / rel, tree / rel)
    subprocess.run(['git', 'apply', *('--include=' + str(f) for f in files), HERE / 'ffmpeg.patch'],
                   cwd=tree, env=os.environ | {'GIT_CEILING_DIRECTORIES': str(work)}, check=True)
    objects = [registered_object(stock, f, tree / f, work / f.with_suffix('.o').name,
                                 '-DCONFIG_LIBVIVE_ID3=1', '-I' + str(link)) for f in files]
    return [*objects, archive]


def run(args):
    work, stock = args.work.resolve(), args.stock.resolve()
    work.mkdir(parents=True, exist_ok=True)
    objects = [] if args.checked else replacements(stock, work, args.native, args.runtime, args.cc)
    traces = []
    for name, build, extra in [('stock', stock, []), ('checked', args.checked or stock, objects)]:
        exe = link_client(build.resolve(), HERE / 'check_header.c', work / name, extra)
        result = subprocess.run([exe], capture_output=True, check=True)
        traces.append((result.stdout, result.stderr))
    if traces[0] != traces[1]:
        for name, (data, log) in zip(('stock', 'checked'), traces):
            (work / (name + '.trace')).write_bytes(data + log)
        raise SystemExit(f'ID3 header, AVIO or dictionary differs in {work}')
    print(traces[0][1].decode().strip())


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True)
    p.add_argument('--checked', type=Path)
    p.add_argument('--work', type=Path, required=True)
    p.add_argument('--native', type=Path, default=ROOT / 'core/.lake/build/bin/nativeC')
    p.add_argument('--runtime', type=Path, default=ROOT / 'core/runtime')
    p.add_argument('--cc', default='clang')
    run(p.parse_args())
