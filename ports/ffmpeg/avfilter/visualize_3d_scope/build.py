"""Build FFmpeg's registered three-dimensional audio scope."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent / 'audio_visualization'
GROUPS = {'flow.vive': ('a3dscope_formats', 'a3dscope_hop', 'a3dscope_activate'),
          'frame.vive': ('a3dscope_clear', 'a3dscope_close', 'a3dscope_picture'),
          'camera.vive': ('a3dscope_camera',), 'plot.vive': ('a3dscope_plot',)}
ROOTS = tuple(root for names in GROUPS.values() for root in names)
FILTER = '--enable-filter=a3dscope'
OPTIONS = (FILTER, '--enable-filter=asetnsamples,asetpts,asendcmd,aformat,aresample,format',
           '--enable-demuxer=pcm_f32le', '--enable-decoder=pcm_f32le', '--enable-encoder=rawvideo',
           '--enable-muxer=rawvideo,framecrc')


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in ('scope3d.h', 'scope3d_adapter.h'):
        shutil.copyfile(HERE / header, out / header)
    for header in ('picture_flow.h', 'picture_flow_api.h', 'picture_plane.h'):
        shutil.copyfile(SHARED / header, out / header)
    conversion = core / 'std/native/float_to_int.vive'
    grants = {'flow.vive': (SHARED / 'flow.vive',), 'plot.vive': (conversion,)}
    modules = [(HERE / file, names, (HERE / file, *grants.get(file, ()))) for file, names in GROUPS.items()]
    return archive_exports(out, native, core / 'runtime', cc, 'scope3d.h', 'libvive_a3dscope.a', modules,
                           ('-O3', '-fno-math-errno', '-fno-signed-zeros', *flags),
                           asm_modules={HERE / 'plot.vive': (conversion,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == '__main__':
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, feature='a3dscope', version3=False, programs=('ffmpeg',))
