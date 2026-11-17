"""Build the AVC picture allocator, frame start and slice scratch storage."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build
from h26x.avc_direct.build import FLAGS

CALLERS = {"storage.vive": ("avc_frame_color", "avc_frame_plane", "avc_frame_scratch"),
           "frame.vive": ("avc_frame_release", "avc_frame_start")}


def library(out, core, native, cc, flags=(), local=False):
    out.mkdir(exist_ok=True, parents=True)
    header = "vive_avc_frames.h"
    adapter = "avc_frames_adapter.h"
    for name in (header, adapter, "avc_frames_storage.h"):
        shutil.copyfile(HERE / name, out / name)
    storage, frame = HERE / "storage.vive", HERE / "frame.vive"
    groups = [(storage, (*CALLERS["storage.vive"], "avc_frame_allocate"), [storage]),
              (frame, CALLERS["frame.vive"], [frame, storage])]
    if local:
        embed_exports(out / adapter, native, core / "runtime", "VIVE_AVC_FRAMES_LOCAL", header, groups)
    return archive_exports(out, native, core / "runtime", cc, header, "libvive_avc_frames.a", groups, flags)


if __name__ == "__main__":
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, unit="h264_slice", groups=CALLERS, version3=False)
