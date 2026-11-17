"""Build the Surface EVC SPS and PPS readers in FFmpeg."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.evc_mux.build import FLAGS

ROOTS = ("evc_ps_read", "evc_ps_close")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for source, name in ((HERE / "vive_evc_parameters.h", "vive_evc_parameters.h"),
                         (HERE / "adapter.h", "evc_parameters_adapter.h"),
                         (HERE / "members.h", "evc_parameter_members.h"),
                         (HERE.parent / "bit_context.h", "h26x_bit_context.h")):
        copyfile(source, out / name)
    sets = HERE / "sets.vive"
    return archive_exports(out, native, runtime, cc, "vive_evc_parameters.h", "libvive_evc_parameters.a",
                           [(sets, (*ROOTS, "evc_ps_capacity"), (sets, HERE / "sps.vive", HERE / "pps.vive", HERE / "vui.vive"))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
