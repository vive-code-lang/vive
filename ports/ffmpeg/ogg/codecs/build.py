"""Compile the checked Ogg identification, header, granule and packet mappings."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from .registration import write_registration


HERE = Path(__file__).resolve().parent
MODULES = {
    'celt': {'celt_controller': ('read',)},
    'dirac': {'dirac': ('header', 'timebase', 'granule', 'old_header', 'old_granule')},
    'ogm': {'ogm': ('header', 'audio_tag', 'parser', 'clock', 'format', 'packet', 'dshow')},
    'skeleton': {'skeleton_controller': ('read',)},
    'speex': {'speex_controller': ('read', 'timing')},
    'theora': {'theora': ('header', 'ident', 'extra_size', 'extra', 'granule', 'packet', 'anchor')},
    'vorbis': {'vorbis_headers': ('ident', 'header', 'comment_trim'), 'vorbis_modes': ('modes', 'frame'),
               'vorbis_packet': ('anchor', 'final'), 'vorbis_extra': ('extra_size', 'extra')},
    'vp8': {'vp8': ('header', 'granule', 'packet', 'anchor')},
}
CALLERS = tuple(('libavformat/oggparse' + codec,
                 tuple(f'ogg_{codec}_{name}' for names in modules.values() for name in names))
                for codec, modules in MODULES.items())


def library(out, native, cc, runtime):
    include = out / 'ogg_codecs'
    include.mkdir(parents=True, exist_ok=True)
    write_registration(native, HERE / 'registration.vive', include, MODULES)
    # Configure probes the pure CELT header before FFmpeg's host functions are linked.
    groups = [(HERE / 'celt.vive', ('ogg_celt_header',), ())]
    for codec, modules in MODULES.items():
        for suffix in ('_abi.h', '_host.h'):
            copyfile(HERE / (codec + suffix), include / (codec + suffix))
        for module, names in modules.items():
            source = HERE / (module + '.vive')
            grants = (source,) if module.endswith('_controller') else ()
            groups.append((source, tuple(f'ogg_{codec}_{name}' for name in names), grants))
    header = include / 'codecs.h'
    header.write_text(''.join(f'#include "{codec}_abi.h"\n' for codec in MODULES))
    return archive_exports(out, native, runtime, cc, 'ogg_codecs/codecs.h', 'libvive_ogg_codecs.a', groups)
