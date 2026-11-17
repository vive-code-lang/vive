from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import archive_exports

PROFILE = ('media_codec_profile', 'media_codec_dimensions')
PACKET = ('media_codec_config_slice', 'media_codec_packet_size', 'media_codec_packet_copy')
OPTIONS = ('media_codec_decoder_fields', 'media_codec_rate', 'media_codec_quantizers', 'media_codec_timing', 'media_codec_output_event')


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ('mediacodec_format.h', 'vive_mediacodec_ids.h', 'vive_mediacodec_encode.h', 'vive_mediacodec_wrapper.h'):
        copyfile(HERE / header, out / header)
    formats = HERE / 'format.vive'
    return archive_exports(out, compiler, runtime, cc, 'mediacodec_format.h', 'libvive_mediacodec_format.a',
                           ((HERE / 'profile.vive', PROFILE, ()), (formats, OPTIONS, (formats,)),
                            (HERE / 'packet.vive', PACKET, ())))
