#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Observe the standalone PNG encoder's actual workspace request on the two multi-IDAT images."""
import argparse
import importlib.util
import json
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tarfile
import tempfile

PIN = '46e7f1c018e7021d0f1e0019b6db8d8b330768a9'
FILES = ('fixtures.py', 'reference.py', 'png_check.py', 'png_file_check.py', 'png_encode_check.py',
         'png_encode.vive', 'png_encode_filter.vive', 'png_file_samples.vive', 'png_output.c',
         'png_output.h', 'png_encode_driver.c')
HERE = Path(__file__).resolve().parent


def stage(repo, dest):
    paths = ['ports/ffmpeg/'+name for name in FILES]
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(['git', '-C', repo, 'archive', PIN, *paths], stdout=archive, check=True)
        archive.seek(0)
        with tarfile.open(fileobj=archive) as tree:
            tree.extractall(dest, filter='data')
    (dest/'source.json').write_text(json.dumps({'revision': PIN, 'files': paths}, indent=2)+'\n')


def run_arm(source, out, arm, core, reference, cc, grid):
    app = out/arm/'ports/ffmpeg'
    app.mkdir(parents=True, exist_ok=True)
    for name in FILES:
        path = app/name
        shutil.copyfile(source/'ports/ffmpeg'/name, path)
        if arm == 'after' and path.suffix == '.vive':
            path.write_text(path.read_text().replace('import storage\n', ''))
    sys.path.insert(0, str(app))
    spec = importlib.util.spec_from_file_location('workspace_png_'+arm, app/'png_encode_check.py')
    check = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(check)
    check.ROOT = core.resolve().parent
    build = out/arm/'products'
    build.mkdir(exist_ok=True)
    native = core.resolve()/'.lake/build/bin/nativeC'
    program = check.build_driver(build, native, cc, False)
    images = []
    args = argparse.Namespace(reference=reference, cli=None)
    for adam in (0, 1):
        directory = out/arm/('adam'+str(adam))
        directory.mkdir(exist_ok=True)
        record = check.check_image(directory, program, args, f'multi-IDAT-adam{adam}', 'rgba', grid, adam, 4)
        if record['idats'] <= 2 or record['adapter_workspace_bytes'] != 3*257*4+1:
            raise ValueError(f'{arm} changes the multi-IDAT output or workspace request')
        images.append(record)
    return {'issuer': str(native), 'images': images}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, default=HERE.parents[4])
    p.add_argument('--source', type=Path, help='source staged by --stage-only on a machine with the public Git revision')
    p.add_argument('--stage-only', action='store_true')
    p.add_argument('--before-core', type=Path)
    p.add_argument('--after-core', type=Path)
    p.add_argument('--reference', type=Path, help='FFmpeg n8.1.1 with PNG encoding and decoding')
    p.add_argument('--cc', default='clang')
    p.add_argument('--artifacts', type=Path, required=True)
    a = p.parse_args()
    out = a.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    source = a.source.resolve() if a.source else out/'source'
    if not a.source:
        stage(a.repo, source)
    if a.stage_only:
        print(source)
        return
    if not a.before_core or not a.after_core or not a.reference:
        p.error('Supply both compiler roots and --reference for the PNG allocation replay')
    rng = random.Random(20261026)
    grid = [[tuple(rng.randbytes(4)) for _ in range(257)] for _ in range(91)]
    reference = a.reference.resolve()
    version = subprocess.check_output([reference, '-version'], text=True).splitlines()[0]
    if version.split()[2].split('-')[0].removeprefix('n') != '8.1.1':
        raise ValueError(f'The reference is not FFmpeg 8.1.1: {version}')
    result = {'source': json.loads((source/'source.json').read_text()), 'reference': version,
              'cc': subprocess.check_output([a.cc, '--version'], text=True).splitlines()[0], 'arms': {}}
    for arm, core in [('before', a.before_core), ('after', a.after_core)]:
        result['arms'][arm] = run_arm(source, out, arm, core, reference, a.cc, grid)
    (out/'report.json').write_text(json.dumps(result, indent=2)+'\n')
    print('Four complete multi-IDAT encodes requested 3,085 adapter bytes each')


if __name__ == '__main__':
    main()
