"""Build the pinned libswresample path, with optional test instrumentation."""
import argparse
from importlib import import_module
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'upstream'))
sys.path.insert(1, str(HERE.parent))
from build import CACHE, REPO, prepare
from native_exports import export_sources

ENGINE = {
    'fir': ('swr_fir_s16',), 'integer': ('swr_fir_integer',), 'point': ('swr_point',),
    'float': ('swr_fir_float',), 'dispatch': ('swr_fir_layout',),
    'timing': ('swr_delay', 'swr_out_bound'),
    'edges': ('swr_reflect',),
}
COMPONENTS = ('bank', 'engine', 'convert', 'dither', 'frame', 'rematrix', 'stream', 'soxr')
SWR_PATCHES = tuple(f'../swresample/{component}/ffmpeg' for component in COMPONENTS)

def component_roots(name, prefix=''):
    roots = import_module(f'swresample.{name}.build').ROOTS
    names = (entry for group in roots.values() for entry in group) if isinstance(roots, dict) else roots
    return tuple(prefix + entry for entry in names)


MATRIX_ROOTS = component_roots('rematrix', 'swr_matrix_')
SWR_CONFIGURED_ROOTS = {'libswresample/rematrix': (('HAVE_X86ASM', 'swr_matrix_pack'),)}
SWR_CALLERS = {
    'libswresample/resample': (*ENGINE['integer'], *ENGINE['point'], *ENGINE['float'],
                               *ENGINE['timing'], *ENGINE['edges'],
                               *component_roots('bank'), *component_roots('engine')),
    'libswresample/resample_dsp': ENGINE['dispatch'],
    'libswresample/audioconvert': component_roots('convert'),
    'libswresample/dither': component_roots('dither'),
    'libswresample/swresample_frame': component_roots('frame'),
    'libswresample/rematrix': tuple(r for r in MATRIX_ROOTS if r != 'swr_matrix_pack'),
    'libswresample/swresample': component_roots('stream'),
}

FLAGS = ['--disable-everything', '--disable-autodetect', '--disable-doc', '--disable-debug',
         '--disable-ffplay', '--enable-ffmpeg', '--enable-ffprobe', '--enable-protocol=file,pipe',
         '--enable-demuxer=wav,pcm_s16le,pcm_u8,nut', '--enable-muxer=wav,pcm_s16le,pcm_u8,nut,framecrc',
         '--enable-decoder=pcm_s16le,pcm_u8,pcm_s32le,pcm_f32le,pcm_f64le', '--enable-encoder=pcm_s16le,pcm_u8,pcm_s32le,pcm_f32le,pcm_f64le',
         '--enable-filter=aresample,aformat,anull,atrim,asetpts,asetnsamples,sine,aeval,amerge']


def library(out, native, runtime, cc, observed=False):
    out.mkdir(parents=True, exist_ok=True)
    objects = []
    groups = [(HERE / (module + '.vive'), roots) for module, roots in ENGINE.items() if module != 'float']
    sources = export_sources(native, out, groups)
    grants = ('--trust-foreign-module', HERE / 'ambient.vive', '--trust-foreign-module', HERE / 'planes.vive')
    sources += export_sources(native, out, [(HERE / 'float.vive', ENGINE['float'])], grants=grants)
    traced = {'swr_point', 'swr_fir_s16', 'swr_fir_integer', 'swr_fir_float'}
    for source in sources:
        entry = source.stem
        obj = source.with_suffix('.o')
        rename = [f'-Dvive_{entry}=observed_{entry}'] if observed and entry in traced else []
        # The scalar floating plane uses FFmpeg's native expression policy.
        fp_flags = ['-fno-math-errno', '-fno-signed-zeros'] if entry == 'swr_fir_float' else []
        subprocess.run([cc, '-O3', *fp_flags, '-std=c11', '-fPIC', *rename,
                        '-I', runtime, '-c', source, '-o', obj], check=True)
        objects.append(obj)
    for component in COMPONENTS:
        installer = import_module(f'swresample.{component}.build')
        objects.extend(installer.install(out, native, runtime, cc))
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
        patches = [HERE / 'ffmpeg.patch', *(HERE / component / 'ffmpeg.patch' for component in COMPONENTS)]
        # Restore the patch inputs before applying the stack. For example,
        # the filter bank and cursor both live in resample.c.
        stock = out / 'src-stock'
        prepare(stock, archive)
        changed = subprocess.check_output(['git', 'apply', '--numstat', '-z', *patches],
                                          cwd=src, env=env, text=True)
        for filename in {row.split('\t', 2)[2] for row in changed.split('\0') if row}:
            (src / filename).write_bytes((stock / filename).read_bytes())
        for patch in patches:
            subprocess.run(['git', 'apply', patch], cwd=src, env=env, check=True)
        lib = library(out / ('link-' + mode), native, runtime, cc, mode == 'observed')
        flags += ['--enable-version3', '--enable-libvive-swr', f'--extra-cflags=-I{HERE} -I{lib.parent}',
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
