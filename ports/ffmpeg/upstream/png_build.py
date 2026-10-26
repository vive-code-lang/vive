"""Build stock or checked FFmpeg PNG/APNG scanlines from the pinned 8.1.1 source."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from build import CACHE, REPO, prepare

OUT = CACHE / 'vive-png-scanlines'
ENTRIES = ('png_unfilter', 'png_unfilter_inplace')
SAN = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']
FLAGS = ['--disable-everything', '--disable-autodetect', '--disable-doc', '--disable-debug', '--disable-ffplay',
         '--enable-ffmpeg', '--enable-ffprobe', '--enable-zlib', '--enable-protocol=file,pipe',
         '--enable-demuxer=image2,image2pipe,rawvideo,image_png_pipe,apng',
         '--enable-muxer=image2,image2pipe,rawvideo,framecrc,framemd5,crc,apng',
         '--enable-decoder=png,apng,pgmyuv,rawvideo', '--enable-encoder=png,apng,rawvideo',
         '--enable-parser=png', '--enable-filter=scale,format,null']


def library(link, native, cc, sanitizer_flags=(), source=HERE.parent/'png.vive'):
    link.mkdir(exist_ok=True, parents=True)
    objs = []
    for name in ENTRIES:
        c, o = link / (name + '.c'), link / (name + '.o')
        with c.open('w') as out:
            subprocess.run([native, 'export', source, name, 'vive_' + name], stdout=out, check=True)
        subprocess.run([cc, '-std=c11', '-O3', '-fPIC', *sanitizer_flags, '-I', REPO / 'core/runtime', '-c', c, '-o', o], check=True)
        objs.append(o)
    subprocess.run(['ar', 'rcs', link / 'libvive_png.a', *objs], check=True)


def build(out, archive, mode, native, cc, jobs, sanitize=False, source=HERE.parent/'png.vive'):
    out.mkdir(exist_ok=True, parents=True)
    src, target = out / ('src-' + mode), out / mode
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = {**os.environ, 'GIT_CEILING_DIRECTORIES': str(out)}
    flags = [*FLAGS, f'--cc={cc}']
    cflags = SAN.copy() if sanitize else []
    ldflags = SAN.copy() if sanitize else []
    if mode == 'vive':
        link = out / 'link'
        library(link, native, cc, cflags, source)
        patch = HERE / 'png.patch'
        if subprocess.run(['git', 'apply', '--reverse', '--check', patch], cwd=src, env=env,
                          capture_output=True).returncode:
            subprocess.run(['git', 'apply', patch], cwd=src, env=env, check=True)
        (src / 'libavcodec/pngdec.c').touch()
        flags += ['--enable-version3', '--enable-libvive-png']
        cflags.append(f'-I{HERE}')
        ldflags.append(f'-L{link}')
    if cflags:
        flags.append('--extra-cflags=' + ' '.join(cflags))
    if ldflags:
        flags.append('--extra-ldflags=' + ' '.join(ldflags))
    subprocess.run([src / 'configure', *flags], cwd=target, env=env, check=True)
    subprocess.run(['make', f'-j{jobs}', 'ffmpeg', 'ffprobe'], cwd=target, env=env, check=True)
    return target


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--mode', choices=('stock', 'vive', 'both'), default='both')
    p.add_argument('--out', type=Path, default=OUT)
    p.add_argument('--archive', type=Path, default=CACHE / 'n8.1.1.tar.gz')
    p.add_argument('--source', type=Path, default=HERE.parent/'png.vive', help='Checked PNG source to place in the opt-in archive')
    p.add_argument('--native-c', type=Path, default=REPO / 'core/.lake/build/bin/nativeC')
    p.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    p.add_argument('--sanitize', action='store_true', help='Instrument the codec, FFmpeg and its link with ASan/UBSan.')
    p.add_argument('-j', type=int, default=min(os.cpu_count() or 1, 8))
    args = p.parse_args()
    for mode in (('stock', 'vive') if args.mode == 'both' else [args.mode]):
        print(build(args.out.resolve(), args.archive.resolve(), mode, args.native_c.resolve(), args.cc, args.j, args.sanitize, args.source.resolve()))
