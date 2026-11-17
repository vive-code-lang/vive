"""Build the checked MXF descriptor writers against FFmpeg's field and AVIO adapters."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avutil.local_exports import NativeLibrary

SOURCE = HERE / "descriptor.vive"
ROOTS = ("mxf_desc_picture", "mxf_desc_sound", "mxf_desc_anc")
LIBRARY = NativeLibrary(HERE, "mxf_descriptors.h", "mxf_descriptors_adapter.h", "VIVE_MXF_DESCRIPTORS_LOCAL",
                        "libvive_mxf_descriptors.a", ((SOURCE, ROOTS, (SOURCE,)),))

if __name__ == "__main__":
    LIBRARY.main(__doc__)
