"""Build the checked SRT muxer and relink a private copy of the pinned FFmpeg tools."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link


NAMES = ('srt_header', 'srt_packet')
SAN = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']
CONTROLS = {
    'initial': ('  set ordinal 1', '  set ordinal 3'),
    'ordinal': ('  add next ordinal 1', '  add next ordinal 2'),
    'arrow': ('u32be 0x202d2d3e', 'u32be 0x207e2d3e'),
}


def recipe(stock, dependency, target, needle):
    rows = subprocess.check_output(['make', '-snW', dependency, 'V=1', target], cwd=stock, text=True)
    line, = (shlex.split(row) for row in rows.splitlines() if needle in row)
    return line


def library(out, native, cc, runtime=None, flags=(), source=None):
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / 'srt_vive.h', out / 'srt_vive.h')
    runtime = runtime or native.resolve().parents[3] / 'runtime'
    module = (source or HERE) / 'mux.vive'
    pairs = [word for name in NAMES for word in (name, 'vive_' + name)]
    subprocess.run([native, 'export-many', module, out, *pairs], check=True)
    objects = []
    for name in NAMES:
        obj = out / (name + '.o')
        subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-I', runtime, *flags, '-c',
                        out / ('vive_' + name + '.c'), '-o', obj], check=True)
        objects.append(obj)
    archive = out / 'libvive_srt.a'
    subprocess.run(['ar', 'rcs', archive, *objects], check=True)
    return archive


def relink(stock, out, native, cc, sanitize=False, mutation=None):
    stock, out = stock.resolve(), out.resolve()
    flags = SAN if sanitize else []
    out.mkdir(parents=True, exist_ok=True)
    source = HERE
    if mutation:
        source = out / 'modules/srt'
        source.mkdir(parents=True, exist_ok=True)
        (source.parent / 'pnm').mkdir(exist_ok=True)
        shutil.copyfile(HERE.parent / 'pnm/text.vive', source.parent / 'pnm/text.vive')
        old, new = CONTROLS[mutation]
        code = (HERE / 'mux.vive').read_text()
        if code.count(old) != 1: raise ValueError('cannot find the source control')
        (source / 'mux.vive').write_text(code.replace(old, new))
    archive = library(out, native, cc, flags=flags, source=source)
    src = (stock / 'src').resolve()
    rel = Path('libavformat/srtenc.c')
    changed = out / 'src' / rel
    changed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src / rel, changed)
    subprocess.run(['git', 'apply', HERE / 'ffmpeg.patch'], cwd=out / 'src',
                   env={**os.environ, 'GIT_CEILING_DIRECTORIES':str(out)}, check=True)
    obj = out / 'srtenc.o'
    compile = recipe(stock, str(Path('src') / rel), 'libavformat/srtenc.o', ' -o libavformat/srtenc.o ')
    for i, arg in enumerate(compile):
        if arg.endswith('/srtenc.c'): compile[i] = changed
        elif arg.endswith('/srtenc.d'): compile[i] = out / 'srtenc.d'
    compile[compile.index('-o') + 1] = obj
    compile[1:1] = ['-I', out, '-I', src / 'libavformat']
    subprocess.run([*compile, *flags], cwd=stock, check=True)
    lib = out / 'libavformat.a'
    shutil.copyfile(stock / 'libavformat/libavformat.a', lib)
    subprocess.run(['ar', 'rcs', lib, obj], check=True)

    for name in ('ffmpeg', 'api', 'io'):
        if name == 'ffmpeg':
            link = recipe(stock, 'libavformat/libavformat.a', 'ffmpeg_g', ' -o ffmpeg_g ')
        else:
            link = client_link(stock)
            link[1:1] = ['-I', stock, '-I', src, HERE / (name + '.c')]
        link = [arg for arg in link if arg != '-Qunused-arguments']
        link[0] = cc
        link[link.index('-o') + 1] = out / name
        link[link.index('-lavformat')] = lib
        subprocess.run([*link, archive, *flags], cwd=stock, check=True)
    return archive


def stock_client(stock, directory):
    for name in ('api', 'io'):
        link = client_link(stock)
        link[1:1] = ['-I', stock, '-I', stock / 'src', HERE / (name + '.c')]
        link[link.index('-o') + 1] = directory / (name + '-stock')
        subprocess.run(link, cwd=stock, check=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock-build', required=True, type=Path)
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('--native-c', required=True, type=Path)
    p.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    p.add_argument('--sanitize', action='store_true')
    p.add_argument('--control', choices=CONTROLS)
    a = p.parse_args()
    relink(a.stock_build, a.out, a.native_c, a.cc, a.sanitize, a.control)
    stock_client(a.stock_build.resolve(), a.out.resolve())
