"""Build the checked raw muxer archive and relink the pinned FFmpeg packet writer."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link
from avutil.rational.build import recipe

NAMES = ('rawenc_packet', 'rawenc_write_range', 'rawenc_data_streams', 'rawenc_filter', 'rawenc_adx_trailer')
SAN = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']
CONTROLS = {
    'empty': ('  bytes.len n pkt', '  set n 0'),
    'adx': ('  call wb32 io count ?', '  add count count 32\n  call wb32 io count ?'),
    'filters': ('  set install 1', '  set install 0'),
    'streams': ('select.eq accepted count 1 1 0', 'select.eq accepted count 2 1 0'),
}


def library(out, native, cc, runtime=None, flags=(), source=None):
    out.mkdir(parents=True, exist_ok=True)
    for header in ('vive_rawenc.h', 'rawenc_vive.h'):
        shutil.copyfile(HERE / header, out / header)
    module = (source or HERE / 'write.vive').resolve()
    runtime = runtime or native.resolve().parents[3] / 'runtime'
    pairs = [part for name in NAMES for part in (name, 'vive_' + name)]
    subprocess.run([native, 'export-many', module, out, *pairs, '--trust-foreign-module', module], check=True)
    objects = []
    for name in NAMES:
        obj = out / (name + '.o')
        subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-I', runtime, *flags, '-c',
                        out / ('vive_'+name+'.c'), '-o', obj], check=True)
        objects.append(obj)
    archive = out / 'libvive_rawenc.a'
    subprocess.run(['ar', 'rcs', archive, *objects], check=True)
    return archive


def relink(stock, out, native, cc, sanitize=False, mutation=None):
    stock, out = stock.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    flags = SAN if sanitize else []
    module = HERE / 'write.vive'
    if mutation:
        old, new = CONTROLS[mutation]
        text = module.read_text()
        if text.count(old) != 1: raise ValueError('cannot find the Vive source control')
        module = out / 'write.vive'
        module.write_text(text.replace(old, new))
    archive = library(out, native, cc, flags=flags, source=module)
    src = (stock / 'src').resolve()
    rel = Path('libavformat/rawenc.c')
    overlay = out / 'src'
    changed = overlay / rel
    changed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src / rel, changed)
    subprocess.run(['git', 'apply', '--include=libavformat/rawenc.c', HERE / 'ffmpeg.patch'], cwd=overlay,
                   env={**os.environ, 'GIT_CEILING_DIRECTORIES': str(out)}, check=True)
    (out / 'config.h').write_text((stock/'config.h').read_text()+'\n#define CONFIG_LIBVIVE_RAWENC 1\n')
    obj = out / 'rawenc.o'
    cmd = recipe(stock, str(Path('src') / rel), 'libavformat/rawenc.o', ' -o libavformat/rawenc.o ')
    for i, arg in enumerate(cmd):
        if arg.endswith('/rawenc.c'): cmd[i] = changed
        elif arg.endswith('/rawenc.d'): cmd[i] = out / 'rawenc.d'
    cmd[cmd.index('-o')+1] = obj
    cmd[1:1] = ['-I', out, '-I', src / 'libavformat']
    subprocess.run([*cmd, *flags], cwd=stock, check=True)
    lib = out / 'libavformat.a'
    shutil.copyfile(stock / 'libavformat/libavformat.a', lib)
    subprocess.run(['ar', 'rcs', lib, obj], check=True)
    for name in ('ffmpeg','api'):
        if name == 'ffmpeg':
            link = recipe(stock, 'libavformat/libavformat.a', 'ffmpeg_g', ' -o ffmpeg_g ')
        else:
            link = client_link(stock)
            link[1:1] = ['-I', stock, '-I', src, HERE / 'api.c']
            stock_cmd = list(link)
            stock_cmd[stock_cmd.index('-o') + 1] = out / 'api-stock'
            subprocess.run(stock_cmd, cwd=stock, check=True)
        link = [arg for arg in link if arg != '-Qunused-arguments']
        link[0] = cc
        link[link.index('-o') + 1] = out / name
        link[link.index('-lavformat')] = lib
        subprocess.run([*link, archive, *flags], cwd=stock, check=True)
    subprocess.run([cc, '-std=c11', '-O2', '-I', out, *flags, HERE/'range.c', archive,
                    '-o', out/'range'], check=True)
    return archive


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock-build', type=Path, help='also relink the full pinned stock tools and API caller')
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('--native-c', required=True, type=Path)
    p.add_argument('--cc', default=os.environ.get('CC','cc'))
    p.add_argument('--sanitize', action='store_true')
    p.add_argument('--control', choices=CONTROLS)
    a = p.parse_args()
    if a.stock_build:
        relink(a.stock_build, a.out, a.native_c, a.cc, a.sanitize, a.control)
    else:
        if a.control: p.error('source controls require the registered comparison build')
        library(a.out.resolve(), a.native_c, a.cc, flags=SAN if a.sanitize else ())
