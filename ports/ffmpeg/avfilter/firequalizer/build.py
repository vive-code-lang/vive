"""Build FFmpeg's expression-controlled finite impulse response equalizer."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    'gain_table.vive': ('fireq_entry', 'fireq_linear', 'fireq_cubic'),
    'convolution.vive': ('fireq_convolute',),
    'design/kernel.vive': ('fireq_response', 'fireq_minimum', 'fireq_dump'),
    'design.vive': ('fireq_generate', 'fireq_publish'),
    'setup.vive': ('fireq_config', 'fireq_close'),
    'stream.vive': ('fireq_frame', 'fireq_request', 'fireq_command'),
}
FILTER = '--enable-filter=firequalizer'
COMPONENTS = (FILTER, '--enable-filter=asetnsamples,asetpts,asendcmd,aresample,aformat,abuffer,abuffersink',
              '--enable-demuxer=pcm_f32le', '--enable-decoder=pcm_f32le', '--enable-encoder=pcm_f32le',
              '--enable-muxer=pcm_f32le,framecrc')


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        shutil.copyfile(header, out / header.name)
    conversion = core / 'std/native/float_to_int.vive'
    dependencies = {'setup.vive': (conversion,)}
    modules = [(HERE / file, names, (HERE / file, *dependencies.get(file, ())))
               for file, names in ROOTS.items()]
    return archive_exports(out, native, core / 'runtime', cc, 'firequalizer.h',
                           'libvive_firequalizer.a', modules,
                           ('-O3', '-fno-math-errno', '-fno-signed-zeros', *flags),
                           asm_modules={HERE / 'setup.vive': (conversion,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == '__main__':
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=('ffmpeg',))
