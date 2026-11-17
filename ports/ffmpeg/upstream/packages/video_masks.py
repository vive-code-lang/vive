"""Synchronized two-, three- and four-input software video mask filters."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / 'avfilter/masks'
FILTERS = ('threshold', 'maskedthreshold', 'maskedclamp', 'maskedmerge', 'maskedmin', 'maskedmax')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ('vive_video_masks.h', 'mask_frames.h', 'mask_io.h'):
        shutil.copyfile(HERE / header, out / header)
    pixels, frames = HERE / 'pixels.vive', HERE / 'frames.vive'
    groups = [(pixels, ('mask_pixel', 'mask_row'), (pixels,)),
              (frames, ('mask_config', 'mask_slice', 'mask_frame'), (frames,))]
    return archive_exports(out, native, runtime, cc, 'vive_video_masks.h', 'libvive_video_masks.a',
                           groups, ('-O3', '-fno-math-errno', '-fno-signed-zeros'))


FRAME = ()
package = Package(feature='video-masks', patch='avfilter/masks/ffmpeg.patch',
                  caller='libavfilter/vf_threshold', roots=FRAME, library=library,
                  additional_callers=tuple(('libavfilter/vf_' + name, FRAME) for name in
                                           ('maskedthreshold', 'maskedclamp', 'maskedmerge', 'maskedminmax')) +
                                     (('libavfilter/vive_video_masks', ('mask_frame', 'mask_config', 'mask_row', 'mask_slice')),),
                  native_options=('--enable-filter=' + ','.join(FILTERS),))
