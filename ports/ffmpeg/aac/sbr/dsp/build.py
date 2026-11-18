"""Build SBR QMF, prediction, energy and noise kernels for both AAC sample formats."""
from pathlib import Path
from shutil import copyfile

from .arm import build as arm
from .rvv import build as rvv

HERE = Path(__file__).resolve().parent
QMF = tuple("aac_sbrdsp_" + name for name in
            ("neg_odd", "pre_shuffle", "post_shuffle", "deint_neg", "deint_bfly", "sum_bands"))


ARCHITECTURES = (arm, rvv)
ASM_MODULES = rvv.ASM_MODULES
PATCHES = ("dsp/ffmpeg.patch", "dsp/arm/ffmpeg.patch", "dsp/rvv/ffmpeg.patch", "dsp/rvv/native-sum-square.patch")
CALLERS = (
    ("libavcodec/arm/sbrdsp_init_arm", ("CONFIG_AAC_DECODER", "ARCH_ARM"), (*arm.ROOTS, *arm.PERMUTATIONS)),
    ("libavcodec/riscv/sbrdsp_init", ("CONFIG_AAC_DECODER", "ARCH_RISCV", "HAVE_RVV"),
     (*rvv.ROOTS, "aac_sbrdsp_sum_bands", "aac_sbrdsp_hf_gain_float")),
)


def roots(kind):
    return tuple(f"aac_sbrdsp_{name}_{kind}" for name in ("sum", "corr", "hf_gen", "hf_gain", "hf_noise"))


def groups():
    qmf = HERE / "qmf.vive"
    samples = HERE.parent / "ps_reconstruction/dsp/samples_float.vive"
    yield qmf, QMF, (qmf,)
    for kind in ("float", "fixed"):
        corr = HERE / f"corr_{kind}.vive"
        hf = HERE / f"hf_{kind}.vive"
        names = roots(kind)
        yield corr, names[:2], (corr,) if kind == "float" else ()
        yield hf, names[2:], (hf, samples) if kind == "float" else ()
    for arch in ARCHITECTURES:
        yield from arch.groups()


def install(out):
    copyfile(HERE / "vive_aac_sbrdsp.h", out / "vive_aac_sbrdsp.h")
    for name in ("autocorr", "qmf", "hf", "dispatch"):
        copyfile(HERE / f"{name}_adapter.h", out / f"aac_sbrdsp_{name}.h")
    for arch in ARCHITECTURES:
        arch.install(out)
