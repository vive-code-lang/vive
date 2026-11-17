from h26x.hevc_refs.build import ALLOC, DPB, FLAGS, RPS, SLICE, library
from . import Package


package = Package("hevc-refs", "h26x/hevc_refs/ffmpeg.patch",
                  "libavcodec/hevc/refs", (*DPB, *SLICE, *RPS, *ALLOC), library, FLAGS)
