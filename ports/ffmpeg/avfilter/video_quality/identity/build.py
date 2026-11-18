"""Build FFmpeg's registered identity and MSAD filters."""
from pathlib import Path

from avfilter.video_build import VideoFilter
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
identity = VideoFilter(
    'video_quality/identity', 'video-identity', 'vf_identity', 'identity,msad',
    'vive_video_identity.h', 'identity_adapter.h',
    {'identity': ('identity_pixels', 'identity_config', 'identity_output', 'identity_slice',
                  'identity_event', 'identity_close')},
    foreign=('identity',), row_bounds='identity_rows_within',
)
FILTERS = '--enable-filter=identity,msad'
OPTIONS = (FILTERS, '--enable-filter=buffer,buffersink,testsrc2,split,vflip,format,metadata',
           '--enable-avdevice', '--enable-indev=lavfi', '--enable-encoder=wrapped_avframe,rawvideo',
           '--enable-decoder=wrapped_avframe,rawvideo', '--enable-muxer=framecrc,null')


if __name__ == '__main__':
    def build_library(out, core, native, cc, flags, local):
        return identity.library(out, native, cc, core / 'runtime')

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, feature=identity.feature,
                           version3=False, programs=('ffmpeg',))
