"""Build checked slice reconstruction for the VP3, VP4 and Theora decoders."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

GROUPS = ((HERE / "slice.vive", ("vp3_render_plane", "vp3_render_slice"),
           tuple(HERE / (s + ".vive") for s in ("slice", "motion", "dequant", "filter"))),
          (HERE / "filter.vive", ("vp3_render_filter", "vp3_render_band"), (HERE / "filter.vive",)))
ROOTS = tuple(name for _, names, _ in GROUPS for name in names)
LIBRARY = NativeLibrary(HERE, "vp3_render_vive.h", "vp3_render_adapter.h", "VIVE_VP3_RENDER_LOCAL",
                        "libvive_vp3_render.a", GROUPS)
library = LIBRARY.build

if __name__ == "__main__":
    LIBRARY.main(__doc__)
