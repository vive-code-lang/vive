"""ARMv7 Advanced SIMD profiles for the FFmpeg SBR DSP table."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
HEADER = "vive_aac_sbrdsp_arm.h"
STAGES = ("enabled", "span", "sum_bands", "sum", "butterfly", "hf_gain", "hf_gen", "hf_noise")
ROOTS = tuple("aac_sbrdsp_arm_" + stage for stage in (*STAGES, "corr"))
PERMUTATIONS = tuple("aac_sbrdsp_" + stage for stage in ("neg_odd", "pre_shuffle", "post_shuffle", "deint_neg"))


def groups():
    source = HERE / "neon.vive"
    numeric = HERE.parents[1] / "ps_reconstruction/dsp/arm/arithmetic.vive"
    yield source, ROOTS[:-1], (source, numeric)
    yield HERE / "correlation.vive", ROOTS[-1:], (numeric,)


def install(out):
    for name in (HEADER, "aac_sbrdsp_arm.h"):
        copyfile(HERE / name, out / name)
