"""Build the Dolby Vision metadata decoder in the registered HEVC software decoder."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.hevc_parser.build import FLAGS

CONTEXT = ("dovi_context_reset", "dovi_context_replace", "dovi_hevc_profile")
MODULES = {
    "context": CONTEXT,
    "metadata": ("dovi_get_metadata", "dovi_attach_metadata"),
    "container": ("dovi_packet", "dovi_emdf", "dovi_copy_payload"),
    "rpu": ("dovi_body",),
    "mapping": ("dovi_mapping",),
    "extensions": ("dovi_extensions",),
}
DECODER = tuple(root for module, names in MODULES.items() if module != "context" for root in names)


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_dovi.h", out / "vive_dovi.h")
    for header in HERE.glob("*_adapter.h"):
        copyfile(header, out / ("vive_dovi_" + header.name))
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    groups = []
    for module, roots in MODULES.items():
        source = HERE / (module + ".vive")
        grants = (source, HERE / "color.vive") if module == "rpu" else (source,)
        groups.append((source, roots, grants))
    return archive_exports(out, native, runtime, cc, "vive_dovi.h", "libvive_dovi.a", groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    (args.out / args.mode / "fftools/resources").mkdir(parents=True, exist_ok=True)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
