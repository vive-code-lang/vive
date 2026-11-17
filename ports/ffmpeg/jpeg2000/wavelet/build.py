"""Build FFmpeg's registered JPEG 2000 discrete wavelet transforms."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

CORE = HERE.parents[3] / "core"
SOURCE = HERE / "transform.vive"
ROOTS = ("j2k_wavelet",)
NATIVE = NativeLibrary(HERE, "j2k_wavelet.h", "j2k_wavelet_adapter.h",
                       "VIVE_J2K_WAVELET_LOCAL", "libvive_j2k_wavelet.a",
                       ((SOURCE, ROOTS, (SOURCE, CORE / "std/ambient_f32.vive",
                                         CORE / "std/ambient_f64.vive")),))

if __name__ == "__main__":
    NATIVE.main(__doc__)
