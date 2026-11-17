"""Build the VP6 model, coefficient and fractional-motion callbacks."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports

MODELS = ("vp6_coefficient_order", "vp6_default_models", "vp6_vector_models",
          "vp6_vector_adjustment", "vp6_coeff_models")
HUFFMAN = ("vp6_huff_weights", "vp6_huff_compare")
ENTROPY = ("vp6_huff_coefficients", "vp6_range_coefficients")
MOTION = ("vp6_filter_motion", "vp6_filter_hv4")
DECODER = MODELS + HUFFMAN + ENTROPY + MOTION
DIAGONAL = ("vp6_filter_diag4",)


def library(out, compiler, cc, runtime, *, local=False):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    models, huff, ranged, motion = (HERE / (name + ".vive") for name in
                                    ("models", "huff_coefficients", "range_coefficients", "filter"))
    four = HERE / "four_tap.vive"
    groups = [(models, MODELS, (models,)), (HERE / "huffman.vive", HUFFMAN, ()),
              (huff, ENTROPY[:1], (huff,)), (ranged, ENTROPY[1:], (ranged,)),
              (motion, MOTION[:1], ())]
    header = "vive_vp6_models.h"
    if local:
        embed_exports(out / "vp6_models_roots.h", compiler, runtime, "VIVE_VP6_MODELS_LOCAL",
                      header, [*groups, (four, MOTION[1:], ())])
        embed_exports(out / "vp6_dsp_roots.h", compiler, runtime, "VIVE_VP6_DSP_LOCAL",
                      header, [(four, DIAGONAL, ())])
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp6models.a",
                           [*groups, (four, MOTION[1:] + DIAGONAL, ())])
