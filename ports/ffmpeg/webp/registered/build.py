"""Build the native WebP callback from the lossless and intra-VP8 readers."""
import argparse
from pathlib import Path
from shutil import copyfile
import subprocess
import sys

HERE = Path(__file__).resolve().parent
WEBP = HERE.parent
PORT = WEBP.parent
CORE = PORT.parents[1] / 'core'
if __name__ == '__main__':
    sys.path.insert(0, str(PORT))
from avutil.local_exports import archive_exports
PACKET = ('webp_registered_packet', 'webp_registered_chunk', 'webp_registered_alpha_span')
ROOTS = PACKET + ('webp_registered_alpha', 'webp_vp8_raster', 'webp_decoder_plane', 'webp_blit_rows', 'webp_vp8_plane')
ENTROPY = {
    'riff': ('webp_info',),
    'entropy': ('webp_entropy_header', 'webp_meta_count', 'webp_registered_pixels'),
    'huffman': ('webp_bank_info', 'webp_groups'),
    'transforms': ('webp_transform_header', 'webp_restore_color', 'webp_restore_palette',
                   'webp_expand', 'webp_rgba'),
    'predict': ('webp_restore_predict',),
}

def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for source, target in [(HERE / 'vive_webp_decoder.h', 'vive_webp_decoder.h'),
                           (HERE / 'decode.inc', 'vive_webp_decode.inc'),
                           (WEBP / 'entropy_image.h', 'vive_webp_entropy_image.h'),
                           (PORT / 'avutil/decoder_planes.h', 'vive_webp_decoder_planes.h')]:
        copyfile(source, out / target)
    modules = [(HERE / 'packet.vive', PACKET), (HERE / 'alpha.vive', ('webp_registered_alpha',)),
               (HERE / 'planes.vive', ('webp_vp8_plane',)),
               (PORT / 'vp8/keyframe.vive', ('webp_vp8_raster',)),
               (PORT / 'avutil/decoder_planes.vive', ('webp_decoder_plane',)),
               (CORE / 'std/strided_copy.vive', ('webp_blit_rows',))]
    modules += [(WEBP / (module + '.vive'), names) for module, names in ENTROPY.items()]
    archive = archive_exports(out, native, runtime, cc, 'vive_webp_decoder.h', 'libvive_webp_decoder.a',
                              [(path, names, ()) for path, names in modules], value_roots=PACKET,
                              procedures={'webp_groups': 'webp_registered_groups',
                                          'webp_vp8_raster': 'vp8_key_raster_filter',
                                          'webp_decoder_plane': 'decoder_writable_plane',
                                          'webp_blit_rows': 'byte_blit_rows'})
    obj = out / 'webp_entropy_storage.o'
    subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-DVIVE_WEBP_REGISTERED', '-I', runtime, '-c', WEBP / 'decode.c',
                    '-o', obj], check=True)
    subprocess.run(['ar', 'r', archive, obj], check=True)
    return archive


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--native-c', type=Path, default=CORE / '.lake/build/bin/nativeC')
    parser.add_argument('--runtime', type=Path, default=CORE / 'runtime')
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    print(library(args.out.resolve(), args.native_c.resolve(), args.cc, args.runtime.resolve()))
