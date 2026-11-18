"""Build the VP5 software decoder syntax, models, coefficient reader and deblocking filter."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import NativeLibrary

READER = HERE / "reader.vive"
HEADER = ("vp5_header",)
MODELS = ("vp5_vector", "vp5_vector_model", "vp5_defaults", "vp5_coefficient_model")
COEFFICIENTS = ("vp5_coefficients",)
EDGE = ("vp5_edge",)
DECODER = HEADER + MODELS + COEFFICIENTS
sources = ((HERE / "header.vive", HEADER, (HERE / "header.vive", READER)),
           (HERE / "models.vive", MODELS, (READER,)),
           (HERE / "coefficients.vive", COEFFICIENTS, (HERE / "coefficients.vive", READER)),
           (HERE / "edge.vive", EDGE, ()))
LIBRARY = NativeLibrary(HERE, "vp5_vive.h", "vp5_adapter.h", "VIVE_VP5_LOCAL", "libvive_vp5.a", sources,
                        host_headers=('vp5_decode_host.h', 'vp5_edge_host.h'))

library = LIBRARY.build


if __name__ == "__main__":
    LIBRARY.main(__doc__)
