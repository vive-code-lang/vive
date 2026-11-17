"""Surface DSP callbacks shared by the floating- and fixed-point AAC PS decoders."""
from pathlib import Path
from shutil import copyfile

from .arm import build as arm
from .rvv import build as rvv
from .x86 import build as x86

HERE = Path(__file__).resolve().parent
LAYOUT = ("aac_psdsp_interleave", "aac_psdsp_deinterleave")
KERNELS = ("energy", "scale", "filter", "decorrelate", "interpolate")


PATCHES = tuple(f"ps_reconstruction/dsp/{section}ffmpeg.patch"
                for section in ("", "arm/", "rvv/", "x86/"))
ARCHITECTURES = (arm, rvv, x86)

# Each ISA initializer imports its selector, numerical variants, and the
# portable roots it reuses. Only the floating-point decoder selects ISA paths.
CALLERS = (
    ("libavcodec/aarch64/aacpsdsp_init_aarch64", ("CONFIG_AAC_DECODER", "ARCH_AARCH64"), arm.ROOTS),
    ("libavcodec/arm/aacpsdsp_init_arm", ("CONFIG_AAC_DECODER", "ARCH_ARM"), arm.ROOTS),
    ("libavcodec/riscv/aacpsdsp_init", ("CONFIG_AAC_DECODER", "ARCH_RISCV", "HAVE_RVV"),
     (*rvv.ROOTS, "aac_psdsp_scale_float", *LAYOUT)),
    ("libavcodec/x86/aacpsdsp_init", ("CONFIG_AAC_DECODER", "ARCH_X86", "HAVE_X86ASM"),
     (*x86.ROOTS, "aac_psdsp_scale_float", *LAYOUT)),
)


def roots(kind):
    return tuple(f"aac_psdsp_{name}_{kind}" for name in KERNELS)


def groups():
    yield HERE / "layout.vive", LAYOUT, ()
    for kind in ("float", "fixed"):
        source = HERE / f"{kind}.vive"
        grants = (source, HERE / "samples_float.vive") if kind == "float" else ()
        yield source, roots(kind), grants
    for arch in ARCHITECTURES:
        yield from arch.groups()


def install(out):
    for name in ("vive_aac_psdsp.h", "aac_psdsp_adapter.h"):
        copyfile(HERE / name, out / name)
    for arch in ARCHITECTURES:
        arch.install(out)
