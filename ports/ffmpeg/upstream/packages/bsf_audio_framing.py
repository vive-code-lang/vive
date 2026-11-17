from bsf.audio_framing.build import AHX, OPUS, library
from . import Package

package = Package(feature="bsf-audio-framing", patch="bsf/audio_framing/ffmpeg.patch",
                  caller="libavcodec/bsf/ahx_to_mp2", roots=AHX, library=library,
                  additional_callers=(("libavcodec/bsf/opus_metadata", OPUS),),
                  caller_conditions=(("libavcodec/bsf/ahx_to_mp2", "CONFIG_AHX_TO_MP2_BSF"),),
                  native_options=("--enable-bsf=ahx_to_mp2,opus_metadata",))
