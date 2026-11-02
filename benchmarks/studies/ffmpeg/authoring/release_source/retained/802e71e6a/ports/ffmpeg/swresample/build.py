"""Build the pinned libswresample path, with optional test instrumentation."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'upstream'))
from build import CACHE, REPO, prepare

FLAGS = ['--disable-everything', '--disable-autodetect', '--disable-doc', '--disable-debug',
         '--disable-ffplay', '--enable-ffmpeg', '--enable-ffprobe', '--enable-protocol=file,pipe',
         '--enable-demuxer=wav,pcm_s16le,pcm_u8,nut,mp3', '--enable-muxer=wav,pcm_s16le,pcm_u8,nut,framecrc',
         '--enable-decoder=pcm_s16le,pcm_u8,pcm_s32le,pcm_f32le,pcm_f64le,mp3,mp3float', '--enable-encoder=pcm_s16le,pcm_u8,pcm_s32le,pcm_f32le,pcm_f64le',
         '--enable-parser=mpegaudio',
         '--enable-filter=aresample,aformat,anull,atrim,asetpts,asetnsamples,sine,aeval,amerge']


def float_objects(source, out, runtime, cc, flags, observed=False):
    out.mkdir(parents=True,exist_ok=True)
    entry = 'vive_swr_fir_float'
    public = 'observed_swr_fir_float' if observed else entry
    # Query the compiler target, which may differ from the build machine.
    probe = subprocess.run([cc,'-std=c11','-mfma','-Werror=implicit-function-declaration','-x','c','-c','-o',os.devnull,'-'],
                           input=b'#if !defined(__FMA__) || !defined(__x86_64__)\n#error unsupported target\n#endif\n'
                                 b'int supported(void) { return __builtin_cpu_supports("fma"); }\n',capture_output=True)
    variants = [(source,public,[])]
    if probe.returncode == 0:
        variants = [(source,'swr_float_portable',[]), (source,'swr_float_fma3',['-mfma']),
                    (HERE/'float_dispatch.c',public,[])]
    objects = []
    for src,symbol,target in variants:
        obj = out/(symbol+'.o')
        rename = [] if symbol == entry else [f'-D{entry}={symbol}']
        subprocess.run([cc,*flags,'-std=c11','-fPIC',*target,*rename,'-I',runtime,'-c',src,'-o',obj],check=True)
        objects.append(obj)
    return objects


def library(out, native, runtime, cc, observed=False):
    out.mkdir(parents=True, exist_ok=True)
    entries = [('fir', 'swr_fir_s16'), ('integer', 'swr_fir_integer'), ('point', 'swr_point'),
               ('floating', 'swr_fir_float')]
    objects = []
    for module, entry in entries:
        source = out / (entry + '.c')
        with source.open('w') as stream:
            subprocess.run([native, 'export', HERE / (module + '.vive'), entry, 'vive_' + entry],
                           stdout=stream, check=True)
        if module == 'floating':
            objects.extend(float_objects(source,out,runtime,cc,['-O3'],observed))
            continue
        obj = source.with_suffix('.o')
        rename = [f'-Dvive_{entry}=observed_{entry}'] if observed else []
        subprocess.run([cc, '-O3', '-std=c11', '-fPIC', *rename, '-I', runtime, '-c', source, '-o', obj], check=True)
        objects.append(obj)
    if observed:
        obj = out / 'swr_trace.o'
        subprocess.run([cc, '-O2', '-std=c11', '-fPIC', '-c', HERE / 'trace.c', '-o', obj], check=True)
        objects.append(obj)
    lib = out / 'libvive_swr.a'
    lib.unlink(missing_ok=True)
    subprocess.run(['ar', 'rcs', lib, *objects], check=True)
    return lib


def build(out, mode, archive, native, runtime, cc, jobs):
    out.mkdir(parents=True, exist_ok=True)
    target = out / mode
    target.mkdir(exist_ok=True)
    src = out / ('src-stock' if mode == 'stock' else 'src-vive')
    prepare(src, archive)
    env = {**os.environ, 'GIT_CEILING_DIRECTORIES': str(out)}
    flags = [*FLAGS, '--cc=' + cc]
    if mode != 'stock':
        patch = HERE / 'ffmpeg.patch'
        if subprocess.run(['git', 'apply', '--reverse', '--check', patch], cwd=src, env=env, capture_output=True).returncode:
            subprocess.run(['git', 'apply', '--check', patch], cwd=src, env=env, check=True)
            subprocess.run(['git', 'apply', patch], cwd=src, env=env, check=True)
        lib = library(out / ('link-' + mode), native, runtime, cc, mode == 'observed')
        flags += ['--enable-version3', '--enable-libvive-swr', '--extra-cflags=-I' + str(HERE),
                  '--extra-ldflags=-L' + str(lib.parent)]
        # make cannot see a static archive supplied via configure's extralibs.
        for name in ('ffmpeg', 'ffprobe'):
            (target / name).unlink(missing_ok=True)
            (target / (name + '_g')).unlink(missing_ok=True)
    subprocess.run([src / 'configure', *flags], cwd=target, env=env, check=True)
    subprocess.run(['make', f'-j{jobs}', 'ffmpeg', 'ffprobe'], cwd=target, env=env, check=True)
    return target


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mode', choices=['stock', 'vive', 'observed'])
    cli.add_argument('--out', type=Path, default=CACHE / 'swresample-registered')
    cli.add_argument('--archive', type=Path, default=CACHE / 'n8.1.1.tar.gz')
    cli.add_argument('--native', type=Path, default=REPO / 'core/.lake/build/bin/nativeC')
    cli.add_argument('--runtime', type=Path, default=REPO / 'core/runtime')
    cli.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    cli.add_argument('-j', type=int, default=4)
    args = cli.parse_args()
    print(build(args.out.resolve(), args.mode, args.archive.resolve(), args.native.resolve(),
                args.runtime.resolve(), args.cc, args.j))
