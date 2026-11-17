"""Build the H.264 macroblock directional deblocking planner."""
from pathlib import Path
from avutil.local_exports import NativeLibrary

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "direction.vive"
ROOTS = ("avc_deblock_direction",)
PROVIDER = NativeLibrary(HERE, "vive_avc_deblock_dir.h", "avc_deblock_dir_adapter.h",
                         "VIVE_AVC_DEBLOCK_DIR_LOCAL", "libvive_avc_deblock_dir.a",
                         ((SOURCE, ROOTS, (SOURCE,)),))


def library(out, compiler, cc, runtime):
    return PROVIDER.build(out, runtime.parent, compiler, cc, local_exports=False)


if __name__ == "__main__":
    PROVIDER.main(__doc__)
