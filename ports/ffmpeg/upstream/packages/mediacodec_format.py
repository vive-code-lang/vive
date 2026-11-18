from mediacodec.build import PACKET, library
from . import Package

WRAPPER = 'libavcodec/mediacodec_wrapper'
DECODE = 'libavcodec/mediacodecdec'
COMMON = 'libavcodec/mediacodecdec_common'
ENCODE = 'libavcodec/mediacodecenc'
VIDEO = ('vp9', 'vp8', 'h264', 'hevc', 'mpeg4', 'av1')
DECODERS = (*VIDEO, 'mpeg2', 'aac', 'amrnb', 'amrwb', 'mp3')

package = Package('mediacodec-format', 'mediacodec/ffmpeg.patch', WRAPPER, ('media_codec_profile',), library,
                  ('--enable-encoder=vp9_mediacodec', '--enable-decoder=vp9_mediacodec'),
                  additional_callers=((COMMON, ('media_codec_output_event',)), (DECODE, ('media_codec_decoder_fields',)),
                           (ENCODE, ('media_codec_dimensions', 'media_codec_rate', 'media_codec_quantizers', 'media_codec_timing', *PACKET))),
                  caller_conditions=((WRAPPER, 'CONFIG_MEDIACODEC'),) +
                                    tuple((caller, f'CONFIG_{codec.upper()}_MEDIACODEC_DECODER') for caller in (DECODE, COMMON) for codec in DECODERS) +
                                    tuple((ENCODE, f'CONFIG_{codec.upper()}_MEDIACODEC_ENCODER') for codec in VIDEO))
