"""Build the checked MPEG Surround parameter reader used by the USAC decoder."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avutil.local_exports import archive_exports
from aac.layout.build import FLAGS
from bsf import annexb_build

ROOTS = ("aac_mps_reshape", "aac_mps_ec_data", "aac_mps_map_indices", "aac_mps_freq_strides")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    copyfile(HERE / "vive_aac_mps.h", out / "vive_aac_mps.h")
    for name in ("entropy", "lossless", "index"):
        copyfile(HERE / (name + "_adapter.h"), out / ("vive_aac_mps_" + name + ".h"))
    entropy, lossless, index = (HERE / (name + ".vive") for name in ("entropy", "lossless", "index"))
    groups = [(entropy, ("aac_mps_pcm_width", "aac_mps_reshape"), (entropy,)),
              (index, ("aac_mps_freq_strides", "aac_mps_map_indices"), (index,)),
              (lossless, ("aac_mps_ec_data",), (lossless, entropy, index))]
    return archive_exports(out, native, runtime, cc, "vive_aac_mps.h", "libvive_aac_mps.a", groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    (args.out / args.mode / "fftools/resources").mkdir(parents=True, exist_ok=True)
    annexb_build.registered(args, HERE, FLAGS, standalone, feature="aac-mps")
