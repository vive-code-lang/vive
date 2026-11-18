"""Build FFmpeg's ProRes inverse block transform and pixel writers."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

TRANSFORM = ("prores_dsp_transform",)
PIXELS = ("prores_dsp_window", "prores_dsp_write", "prores_dsp_write_alias")
ROOTS = TRANSFORM + PIXELS
LIBRARY = NativeLibrary(HERE, "prores_dsp_vive.h", "prores_dsp_adapter.h",
                        "VIVE_PRORES_DSP_LOCAL", "libvive_prores_dsp.a",
                        ((HERE / "idct.vive", TRANSFORM, ()), (HERE / "pixels.vive", PIXELS, ())))

if __name__ == "__main__":
    LIBRARY.main(__doc__)
