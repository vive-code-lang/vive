"""Build the registered FFmpeg speech transcription filter with whisper.cpp."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    'setup.vive': ('whisper_init', 'whisper_close', 'whisper_formats', 'whisper_log_level'),
    'audio.vive': ('whisper_audio_copy', 'whisper_audio_frame'),
    'stream.vive': ('whisper_activate',),
    'transcription.vive': ('whisper_transcribe',),
    'transcript/text.vive': ('whisper_clean', 'whisper_record', 'whisper_duration_text'),
}
FILTER = '--enable-filter=whisper'
COMPONENTS = ('--enable-whisper', FILTER,
              '--enable-filter=ametadata,asetnsamples,asetpts,aresample,aformat,abuffer,abuffersink',
              '--enable-demuxer=pcm_f32le', '--enable-decoder=pcm_f32le', '--enable-encoder=pcm_f32le',
              '--enable-muxer=pcm_f32le,framecrc')


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        shutil.copyfile(header, out / header.name)
    conversion = core / 'std/native/float_to_int.vive'
    dependencies = {name: (conversion,) for name in ('audio.vive', 'transcription.vive')}
    modules = [(HERE / file, names, (HERE / file, *dependencies.get(file, ())))
               for file, names in ROOTS.items()]
    return archive_exports(out, native, core / 'runtime', cc, 'whisper_filter.h',
                           'libvive_whisper_host.a', modules,
                           ('-O3', '-fno-math-errno', '-fno-signed-zeros', *flags),
                           asm_modules={HERE / file: kinds for file, kinds in dependencies.items()})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == '__main__':
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, feature='whisper-host',
                            version3=False, programs=('ffmpeg',))
