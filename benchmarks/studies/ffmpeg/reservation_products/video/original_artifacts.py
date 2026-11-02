#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Reissue the retained JPEG-LS, VP8 and CYUV objects and build the five JPEG-LS ELF profiles."""
import argparse
import importlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
COMMON = ('ports/ffmpeg/bsf/annexb_build.py', 'ports/ffmpeg/upstream/build.py',
          'ports/ffmpeg/avutil/local_exports.py', 'ports/ffmpeg/avutil/local_exports.h', 'core/std')
PROJECTS = {
    'jls-golomb': ('aee1cbbf4', ('ports/ffmpeg/mjpeg/jpegls_golomb', 'ports/ffmpeg/mjpeg/jpegls_state', *COMMON)),
    'jls-sample': ('9afe47673', ('ports/ffmpeg/mjpeg/jpegls_sample', 'ports/ffmpeg/mjpeg/jpegls_state', *COMMON)),
    'vp8-control': ('5f93f14cdf87c4f8bb27dce121d15bc9eeec3a44', ('ports/ffmpeg/vp8', 'ports/ffmpeg/upstream/build.py', 'core/std')),
    'vp8-selected': ('17264311063ebb147a866ce8863d0b96de470605', ('ports/ffmpeg/vp8', 'ports/ffmpeg/upstream/build.py', 'core/std')),
    'cyuv-port': ('dcb112d5e9e7490f3cf5a64a09c5c01741e2c80c', ('ports/ffmpeg/cyuv', *COMMON)),
}
ISSUERS = {
    'jls': '7ac5df1021e293d72f78cc14f03738abe1ec3a1e',
    'vp8': '17264311063ebb147a866ce8863d0b96de470605',
    'cyuv': 'c6a2bfdcf33783e1459468f1f8ec0789e952f70a',
}
PROFILES = ('ordinary-stock', 'ordinary-external', 'ordinary-local', 'sanitized-stock', 'sanitized-local')


def stage(repo, sources):
    for name, (revision, roots) in PROJECTS.items():
        files = subprocess.check_output(['git', '-C', repo, 'ls-tree', '-r', '--name-only',
                                         revision, *roots], text=True).splitlines()
        files = [f for f in files if f.endswith(('.py', '.vive', '.h', '.patch'))]
        data = subprocess.check_output(['git', '-C', repo, 'archive', revision, *files])
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            archive.extractall(sources / name, filter='data')
        print(name, subprocess.check_output(['git', '-C', repo, 'rev-parse', revision], text=True).strip())


def port(source):
    sys.path.insert(0, str(source / 'ports/ffmpeg'))
    os.environ['VIVE_STDLIB'] = str(source / 'core/std')
    os.chdir(source / 'core')


def report(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + '\n')


def extent(obj, symbol):
    sections = subprocess.check_output(['size', '-A', obj], text=True).splitlines()
    symbols = subprocess.check_output(['nm', '-S', '--defined-only', obj], text=True).splitlines()
    return {'object_bytes': obj.stat().st_size,
            'text_bytes': sum(int(s.split()[1]) for s in sections if s.split()[:1] == ['.text']),
            'symbol_bytes': int(next(s.split()[1] for s in symbols if s.split()[-1] == symbol), 16)}


def exports(args):
    from_path = args.sources / args.project
    port(from_path)
    core = args.core
    native = args.native or core / '.lake/build/bin/nativeC'
    target = args.out
    compiler = args.cc
    if args.project.startswith('vp8-'):
        from vp8 import coeffs_build
        archive = coeffs_build.library(target, native, compiler, core / 'runtime')
        unit = target / 'vp8_decode_coefficients.c'
        symbol = 'vive_vp8_decode_coefficients'
        values = {symbol: {'generated_c_bytes': unit.stat().st_size,
                           **extent(unit.with_suffix('.o'), symbol)}}
    else:
        package = 'cyuv' if args.project == 'cyuv-port' else 'mjpeg.jpegls_golomb'
        module = importlib.import_module(package + '.build')
        from bsf.annexb_build import SAN
        archive = module.library(target, core, native, compiler, SAN if args.sanitize else [], args.local)
        values = {}
        for unit in sorted(target.glob('vive_*.c')):
            values[unit.stem] = {'generated_c_bytes': unit.stat().st_size,
                                 **extent(unit.with_suffix('.o'), unit.stem)}
    report(target / 'artifact.json', {'project': args.project, 'source': args.source_revision or PROJECTS[args.project][0],
                                     'compiler': compiler, 'issuer': args.issuer or str(native),
                                     'local': args.local, 'sanitized': args.sanitize,
                                     'archive_bytes': archive.stat().st_size, 'exports': values})


def elf(args):
    project = args.sources / 'jls-sample'
    port(project)
    from bsf import annexb_build
    from mjpeg.jpegls_state import build as state
    from mjpeg.jpegls_sample import build as sample
    from upstream.build import prepare

    out = args.out / args.profile
    out.mkdir(parents=True, exist_ok=True)
    src, build = out / 'src', out / 'build'
    prepare(src, args.archive)
    build.mkdir(exist_ok=True)
    flags = [*annexb_build.COMMON, *state.FLAGS, '--cc=' + args.cc]
    sanitized = args.profile.startswith('sanitized')
    checked = not args.profile.endswith('stock')
    local = args.profile.endswith('local')
    cflags = annexb_build.SAN.copy() if sanitized else []
    ldflags = cflags.copy()
    if checked:
        link = out / 'link'
        for module in (state, sample):
            name = module.HERE.name
            module.library(link, args.core, args.core / '.lake/build/bin/nativeC',
                           args.cc, cflags[:len(annexb_build.SAN)] if sanitized else [], local)
            patch = module.HERE / 'ffmpeg.patch'
            if subprocess.run(['git', 'apply', '--reverse', '--check', patch], cwd=src,
                              capture_output=True).returncode:
                subprocess.run(['git', 'apply', patch], cwd=src, check=True)
            flags.append('--enable-libvive-' + name.replace('_', '-'))
        cflags.append('-I' + str(link))
        ldflags.append('-L' + str(link))
        flags.append('--enable-version3')
    if cflags:
        flags.append('--extra-cflags=' + ' '.join(cflags))
    if ldflags:
        flags.append('--extra-ldflags=' + ' '.join(ldflags))
    subprocess.run([src / 'configure', *flags], cwd=build, check=True)
    subprocess.run(['make', '-j' + str(args.jobs), 'ffmpeg', 'ffprobe'], cwd=build, check=True)
    programs = {}
    for name in ('ffmpeg', 'ffprobe'):
        exe = build / name
        version = subprocess.check_output([exe, '-version'], text=True).splitlines()[0]
        programs[name] = {'elf_bytes': exe.stat().st_size, 'version': version}
    if checked:
        annexb_build.check_registered_exports(build, 'jpegls', state.GROUPS, local)
        annexb_build.check_registered_exports(build, 'jpeglsdec', sample.GROUPS, local)
    report(out / 'artifact.json', {'profile': args.profile, 'source': PROJECTS['jls-sample'][0],
                                  'issuer': ISSUERS['jls'], 'configure': flags, 'programs': programs})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    subs = p.add_subparsers(dest='mode', required=True)
    s = subs.add_parser('stage')
    s.add_argument('--repo', type=Path, default=Path.cwd())
    s.add_argument('--sources', type=Path, required=True)
    for mode in ('exports', 'elf'):
        s = subs.add_parser(mode)
        s.add_argument('--sources', type=Path, required=True)
        s.add_argument('--core', type=Path, required=True)
        s.add_argument('--out', type=Path, required=True)
        s.add_argument('--cc', default='clang-18')
        if mode == 'exports':
            s.add_argument('project', choices=('jls-golomb', 'vp8-control', 'vp8-selected', 'cyuv-port'))
            s.add_argument('--native', type=Path, help='use a separately retained original issuer')
            s.add_argument('--issuer', help='source revision or retained compiler role')
            s.add_argument('--source-revision', help='revision of the supplied port source')
            s.add_argument('--sanitize', action='store_true')
            s.add_argument('--local', action='store_true')
        else:
            s.add_argument('profile', choices=PROFILES)
            s.add_argument('--archive', type=Path, required=True)
            s.add_argument('-j', '--jobs', type=int, default=8)
    a = p.parse_args()
    for name in ('repo', 'sources', 'core', 'out', 'archive'):
        if hasattr(a, name):
            setattr(a, name, getattr(a, name).resolve())
    if getattr(a, 'native', None) is not None:
        a.native = a.native.resolve()
    if a.mode == 'stage':
        stage(a.repo, a.sources)
    elif a.mode == 'elf':
        elf(a)
    else:
        exports(a)


if __name__ == '__main__':
    main()
