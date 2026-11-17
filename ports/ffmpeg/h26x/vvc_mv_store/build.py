"""Build the VVC decoder with checked motion-field storage and geometric partitions."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS
from upstream.registration import checked_tables

GROUPS = {"grid.vive": ("vvc_mvf_fill", "vvc_mvf_intra", "vvc_mvf_store"),
          "gpm.vive": ("vvc_mvf_gpm",), "affine.vive": ("vvc_mvf_affine",)}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    header = "vive_vvc_mv_store.h"
    for name in (header, "vvc_mv_store_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "vvc_mvs" / "field.h", out / "vive_vvc_motion_field_layout.h")
    with (out / "vive_vvc_gpm_tables.h").open("w") as output:
        for name, width, values in checked_tables(native, HERE / "tables.vive"):
            signed = name.endswith("_lut")
            numbers = [str(v - 256 if signed and v >= 128 else v) for v in values]
            print(f"const {'int8_t' if signed else 'uint8_t'} {name}[{len(numbers)}] = {{", file=output)
            for i in range(0, len(numbers), 16):
                print("    " + ", ".join(numbers[i:i+16]) + ",", file=output)
            print("};", file=output)
    groups = [(HERE / file, roots, (HERE / file,) if file == "affine.vive" else ())
              for file, roots in GROUPS.items()]
    return archive_exports(out, native, runtime, cc, header, "libvive_vvc_mv_store.a", groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
