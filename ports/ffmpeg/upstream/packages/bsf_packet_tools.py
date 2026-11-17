"""Public packet inspection and expression-driven byte noise."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "bsf/packet_tools"
NOISE = ("bsf_noise_init", "bsf_noise_packet", "bsf_noise_read", "bsf_noise_write")
SHOW = ("bsf_showinfo",)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_bsf_tools.h", "bsf_noise_adapter.h", "bsf_showinfo_adapter.h"):
        copyfile(HERE / name, out / name)
    noise = HERE / "noise.vive"
    show = HERE / "showinfo.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_bsf_tools.h", "libvive_bsf_tools.a",
                           [(noise, NOISE, (noise,)), (show, SHOW, (show,))])


package = Package("bsf-tools", "bsf/packet_tools/ffmpeg.patch", "libavcodec/bsf/noise", NOISE,
                  library, ("--enable-bsf=noise,showinfo",),
                  additional_callers=(("libavcodec/bsf/showinfo", SHOW),))
