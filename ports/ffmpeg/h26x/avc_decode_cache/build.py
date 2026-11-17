"""Build the H.264 decoder's shared CAVLC/CABAC neighbour and prediction caches."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.avc_cavlc_intra.build import FLAGS
from upstream.registration import checked_tables

SOURCES = {"neighbours.vive": "avc_decode_neighbours", "edges.vive": "avc_decode_edges",
           "motion.vive": "avc_decode_motion_list"}
ROOTS = tuple(SOURCES.values())


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_avc_decode_cache.h"
    for name in (header, "avc_decode_cache_adapter.h", "motion_api.h", "motion_adapter.h"):
        copyfile(HERE / name, out / name)
    table, = (values for name, _, values in checked_tables(native, HERE / "neighbours.vive")
              if name == "avc_left_block_rows")
    rows = [", ".join(map(str, table[i:i+32])) for i in range(0, len(table), 32)]
    (out / "avc_decode_left_blocks.h").write_text(
        "static const uint8_t ff_vive_avc_left_blocks[][32] = {\n"
        + "".join("    {" + row + "},\n" for row in rows) + "};\n")
    groups = [(HERE / source, (root,), ()) for source, root in SOURCES.items()]
    return archive_exports(out, native, runtime, cc, header, "libvive_avc_decode_cache.a",
                           groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
