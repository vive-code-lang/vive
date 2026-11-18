"""Build the original speech-filter API against its checked integer and floating workers."""
from pathlib import Path
from shutil import copyfile
import subprocess

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FIXED = ("celp_convolve", "celp_lp_synthesis")
FIR = ("celp_circ_add", "celp_fir")
POLE = ("celp_all_pole",)
MIPS = ("celp_mips_pole", "celp_mips_fir")


def legacy_mips_fpu(cc, cflags):
    source = """#if defined(__mips__) && defined(__mips_hard_float) && (!defined(__mips_isa_rev) || __mips_isa_rev < 6)
legacy
#endif
"""
    return subprocess.check_output([cc, *cflags, "-E", "-P", "-x", "c", "-"],
                                   input=source, text=True).strip() == "legacy"


SCHEDULE_PRODUCTS = (("libvive_celp_probe.a", "celp"), ("vive_celp/schedule_probe.h", "celp"))


def build_pole_probe(link, compiler, cc, runtime, cflags=()):
    headers = link / "vive_celp"
    headers.mkdir(parents=True, exist_ok=True)
    for name in ("arithmetic.h", "fir_defaults.h", "operand_profiles.h", "pole_api.h", "probe_values.h", "schedule_probe.h"):
        copyfile(HERE / name, headers / name)
    pole = HERE / "synthesis.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_celp/pole_api.h",
                           "libvive_celp_probe.a", [(pole, ("celp_disjoint",), (pole,))],
                           ("-O3", "-fno-math-errno", "-fno-signed-zeros", *cflags))


def library(link, compiler, cc, runtime, *, cflags=()):
    headers = link / "vive_celp"
    build_pole_probe(link, compiler, cc, runtime, cflags)
    for name in ("codec_adapter.h", "fixed_api.h", "fixed_adapter.h", "fir_api.h", "fir_adapter.h",
                 "fir_schedule_probe.h", "pole_adapter.h", "mips_adapter.h"):
        copyfile(HERE / name, headers / name)
    copyfile(HERE / "vive_celp.h", link / "vive_celp.h")
    copyfile(HERE.parent / "avutil/overlap_view.h", link / "overlap_view.h")
    pole, fir = HERE / "synthesis.vive", HERE / "fir.vive"
    groups = [(HERE / "fixed.vive", FIXED, ()), (fir, FIR, (fir,)),
              (pole, POLE, (pole,))]
    asm = {}
    if legacy_mips_fpu(cc, cflags):
        mips = HERE / "mips.vive"
        groups.append((mips, MIPS, (mips,)))
        asm[mips] = (mips,)
    return archive_exports(link, compiler, runtime, cc, "vive_celp.h", "libvive_celp.a", groups,
                           ("-O3", "-fno-math-errno", "-fno-signed-zeros", *cflags), asm_modules=asm)
