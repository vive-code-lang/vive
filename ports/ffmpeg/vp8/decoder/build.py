"""Build the checked VP8 raster and its FFmpeg frame-ownership adapter."""
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory
import subprocess

from native_exports import export_sources

HERE = Path(__file__).resolve().parent
VP8 = HERE.parent
ROOTS = {
    'container': ('vp8_frame_header',),
    'reference': ('vp8_picture_grid', 'vp8_live_slots', 'vp8_free_slot', 'vp8_next_refs', 'vp8_restore_entropy'),
    'session': ('vp8_key_entropy', 'vp8_packet_policy'),
    'keyframe': ('vp8_prepared_key_raster',),
    'inter_raster': ('vp8_inter_raster', 'vp8_padded_inter_raster'),
    'file': ('vp8_crop',),
    'planes': ('vp8_picture_plane',),
}


def library(out, compiler, cc, runtime, *, cflags=()):
    out.mkdir(parents=True, exist_ok=True)
    groups = [(VP8 / (module + '.vive'), roots) for module, roots in ROOTS.items()]
    headers = ('vp8_raster.h', 'vp8_picture.h', 'vp8_frame.h', 'vp8_avcodec.h')
    flags = ['-std=c11', '-O2', '-fPIC', *cflags, '-I', runtime, '-include', HERE / 'vp8_raster.h']
    with TemporaryDirectory(dir=out) as name:
        stage = Path(name)
        generated = export_sources(compiler, stage, groups)
        objects = []
        for unit in (*generated, HERE / 'picture.c'):
            obj = stage / (unit.stem + '.o')
            subprocess.run([cc, *flags, '-c', unit, '-o', obj], check=True)
            objects.append(obj)
        archive = stage / 'libvive_vp8_decoder.a'
        subprocess.run(['ar', 'rcs', archive, *objects], check=True)
        for header in headers:
            copyfile(HERE / header, stage / header)
        for artifact in (*generated, *objects, *(stage / header for header in headers), archive):
            artifact.replace(out / artifact.name)
    return out / archive.name
