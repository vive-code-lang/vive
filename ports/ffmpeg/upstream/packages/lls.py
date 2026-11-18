"""Linear least-squares covariance, fitting and prediction on FFmpeg's LLSModel."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from . import Package

PORT = Path(__file__).resolve().parents[2]
HERE = PORT / "avutil/lls"
MODEL = ("lls_setup", "lls_update", "lls_predict")
ROOTS = (*MODEL, "lls_factorize")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_lls.h"
    for path in (HERE / header, PORT / "avutil/overlap_view.h", PORT / "lpc/lpc_rounding.h"):
        shutil.copyfile(path, link / path.name)
    model, factor = HERE / "model.vive", HERE / "factor.vive"
    math = PORT / "lpc/lpc_math.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_lls.a",
                           ((model, MODEL, (math,)), (factor, ("lls_factorize",), (math,))),
                           flags=("-fno-math-errno", "-fno-signed-zeros"),
                           asm_modules={model: (model, PORT / "avutil/float_dsp/rvv.vive")})


package = Package("lls", "avutil/lls/ffmpeg.patch", "libavutil/lls", ROOTS, library, ())
