"""Build both FFmpeg CBS fragment implementations from the shared Surface procedures."""
import argparse
import os
from pathlib import Path
from cbs.instances import archive

HERE = Path(__file__).resolve().parent
ROOTS = ("cbs_frag_plan", "cbs_frag_insert", "cbs_frag_delete", "cbs_frag_reset", "cbs_frag_discard")


def library(link, compiler, cc, runtime):
    rows = HERE / "rows.vive"
    return archive(link, compiler, runtime, cc, HERE, "vive_cbs_fragment.h", ("cbs_fragment_adapter.h",),
                   "libvive_cbs_fragment.a", ((rows, ROOTS, (rows,)),))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
