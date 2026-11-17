"""Build the HEVC configuration-record reader and software decoder reload path."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.hevc_parser.build import FLAGS

READER = ("hevc_read_configuration",)
DECODER = ("hevc_apply_configuration",)


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_hvcc.h", "hevc_hvcc_adapter.h", "hevc_configuration_context.h"):
        copyfile(HERE / name, out / name)
    wire, decoder = HERE / "configuration.vive", HERE / "decoder.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_hvcc.h", "libvive_hevc_hvcc.a",
                           [(wire, (*READER, "hevc_extra_shape"), (wire,)), (decoder, DECODER, (decoder,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
