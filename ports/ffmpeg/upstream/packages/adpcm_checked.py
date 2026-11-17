from adpcm.family.build import FLAGS, DECODE_ROOTS, ENCODE_ROOTS, library as build_library
from . import Package

HVQM = ("game_hvqm_packet", "game_hvqm_plane")


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(feature="adpcm_family", patch="adpcm/family/ffmpeg.patch",
                  native_patches=("registration.patch", "../encoders/registration.patch", "lifecycle.patch"),
                  caller="libavcodec/adpcm",
                  roots=tuple(name for names in DECODE_ROOTS.values() for name in names if name not in HVQM),
                  configured_roots=tuple((flag, root) for flag in
                                         ("CONFIG_ADPCM_IMA_HVQM2_DECODER", "CONFIG_ADPCM_IMA_HVQM4_DECODER")
                                         for root in HVQM),
                  additional_callers=(("libavcodec/adpcmenc",
                                       tuple(name for names in ENCODE_ROOTS.values() for name in names)),),
                  library=library, native_options=tuple(FLAGS))
